-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A1.2. Algebra of the sharp bounds, with the scales kept explicit. -/

def scale (U : ℕ → Set (Euc d)) (i : ℕ) := sizeAtOne (U i)

theorem scale_nonneg (U : ℕ → Set (Euc d)) (i : ℕ) : 0 ≤ scale U i := by
  unfold scale sizeAtOne translation
  exact div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg)
    (mul_nonneg zero_le_one (integral_nonneg fun _ => abs_nonneg _))

theorem scale_pos {U : ℕ → Set (Euc d)} (h : Flat U) :
    ∀ᶠ i in atTop, 0 < scale U i := by
  filter_upwards [(h 1 zero_lt_one).eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with i hi
  exact (scale_nonneg U i).lt_of_ne (by
    intro he
    change (0:ℝ) < translation (U i) 1 / scale U i at hi
    simp [← he] at hi)

theorem cap_nonneg (K : Set (Euc d)) (h : ℝ) : 0 ≤ cap h K := by
  unfold cap
  apply Real.sInf_nonneg
  rintro c ⟨v, _, _, rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (energy_nonneg _))

theorem coeff_pos (q : Heat) {t : ℝ} (ht : 0 < t) : 0 < q.coeff t := by
  cases q <;> simp only [Heat.coeff] <;> positivity

def Limit (m f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => f i / m i) atTop (𝓝 a)

def Excess (m k f : ℕ → ℝ) (a c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, c * k i - ε * m i ≤ f i - a * m i

variable {m k f g v : ℕ → ℝ} {a c : ℝ}

theorem Excess.weaken (h : Excess m k f a c) (hk : ∀ i, 0 ≤ k i) {b : ℝ} (hb : b ≤ c) :
    Excess m k f a b := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hb (hk i)) le_rfl).trans hi

theorem Excess.lower (h : Excess m k f a c) (hm : ∀ᶠ i in atTop, 0 < m i)
    (hk : ∀ i, 0 ≤ k i) (hc : 0 < c) : Lower atTop (fun i => f i / m i) a := by
  intro b hb
  filter_upwards [hm, h (a-b) (by linarith)] with i hi he
  exact (le_div_iff₀ hi).mpr (by linarith [mul_nonneg hc.le (hk i)])

theorem Excess.necessary (h : Excess m k f a c) (hm : ∀ᶠ i in atTop, 0 < m i)
    (hk : ∀ i, 0 ≤ k i) (hc : 0 < c) (hf : Limit m f a) : Limit m k 0 := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hm] with i hi using hb.trans_le (div_nonneg (hk i) hi.le)
  · intro b hb
    have hε := half_pos (mul_pos hc hb)
    filter_upwards [hm, h _ hε, hf.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))]
      with i hi he hu
    have hu' := (div_lt_iff₀ hi).mp hu
    exact (div_lt_iff₀ hi).mpr ((mul_lt_mul_iff_right₀ hc).mp (by linarith))

theorem excess_of_gap (hm : ∀ᶠ i in atTop, 0 < m i)
    (hg : Limit m g a) (hv : Limit m v 0)
    (h : ∀ᶠ i in atTop, c * k i ≤ v i + f i - g i) : Excess m k f a c := by
  intro ε hε
  have H : Limit m (fun i => g i - v i) a := by
    unfold Limit at *
    simpa only [sub_div, sub_zero] using hg.sub hv
  filter_upwards [hm, h, H.eventually (lt_mem_nhds (sub_lt_self a hε))] with i hi he hl
  have := (lt_div_iff₀ hi).mp hl
  linarith

theorem Limit.of_gap_le (hm : ∀ᶠ i in atTop, 0 < m i)
    (hg : Limit m g a) (hv : Limit m v 0) {w : ℕ → ℝ} (hw : Limit m w 0)
    (h : ∀ᶠ i in atTop, 0 ≤ v i + f i - g i ∧ v i + f i - g i ≤ w i) :
    Limit m f a := by
  unfold Limit at *
  have H := hg.sub hv
  rw [sub_zero] at H
  have H' := H.add hw
  rw [add_zero] at H'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' H H' ?_ ?_
  · filter_upwards [hm, h] with i hi he
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [he.1]) hi.le
  · filter_upwards [hm, h] with i hi he
    rw [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [he.2]) hi.le

variable {U : ℕ → Set (Euc d)} {E σ τ t : ℝ} {q : Heat}

theorem heat_iff (ht : 0 < t) :
    Tendsto (normHeat U q t) atTop (𝓝 1) ↔
      Limit (scale U) (fun i => q.value (U i) t) (q.coeff t) := by
  unfold normHeat Limit scale
  have hn := (coeff_pos q ht).ne'
  constructor
  · intro h
    have H := h.mul_const (q.coeff t)
    rw [one_mul] at H
    simpa only [normHeat, mul_comm (q.coeff t), ← div_div, div_mul_cancel₀ _ hn,
      scale] using H
  · intro h
    have H := h.div_const (q.coeff t)
    rw [div_self hn] at H
    simpa only [normHeat, mul_comm (q.coeff t), div_div, scale] using H

theorem spectral_iff (hE : 0 < E) :
    Tendsto (normSpectral U σ E) atTop (𝓝 (surfaceCoeff d σ)) ↔
      Limit (scale U) (fun i => deficit (U i) σ E) (surfaceCoeff d σ / Real.sqrt E) := by
  unfold normSpectral Limit scale
  have hn := (Real.sqrt_pos.mpr hE).ne'
  constructor
  · intro h
    have H := h.div_const (Real.sqrt E)
    simpa only [normSpectral, mul_div_assoc, mul_div_cancel_left₀ _ hn, scale] using H
  · intro h
    have H := h.const_mul (Real.sqrt E)
    rw [mul_div_cancel₀ _ hn] at H
    simpa only [normSpectral, mul_div_assoc, scale] using H

def HeatExcess (U : ℕ → Set (Euc d)) (q : Heat) (t τ c : ℝ) : Prop :=
  Excess (scale U) (fun i => crackCost (U i) 1 τ) (fun i => q.value (U i) t) (q.coeff t) c

def SpectralExcess (U : ℕ → Set (Euc d)) (σ E τ c : ℝ) : Prop :=
  Excess (scale U) (fun i => crackCost (U i) 1 τ) (fun i => deficit (U i) σ E)
    (surfaceCoeff d σ / Real.sqrt E) c

theorem combine (hh : ∀ q, HeatExcess U q t τ c) (hs : SpectralExcess U σ E τ c) :
    Quantitative U t E σ τ c := by
  intro ε hε
  filter_upwards [hh .trace ε hε, hh .content ε hε, hh .resolvent ε hε, hs ε hε]
    with i h1 h2 h3 h4
  refine ⟨fun q => ?_, ?_⟩
  · cases q
    · exact h1
    · exact h2
    · exact h3
  · rwa [div_mul_eq_mul_div] at h4

theorem heat_sharp (h : Flat U) (ht : 0 < t)
    (hx : ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∃ c : ℝ, 0 < c ∧ HeatExcess U q t τ c)
    (hs : SmallCracks U → Limit (scale U) (fun i => q.value (U i) t) (q.coeff t)) :
    SharpAt atTop (normHeat U q t) 1 (SmallCracks U) := by
  have hm := scale_pos h
  have hp := coeff_pos q ht
  constructor
  · obtain ⟨c, hc, he⟩ := hx (1/4) (by norm_num) (by norm_num)
    intro b hb
    have hl := Excess.lower he hm (fun _ => cap_nonneg _ _) hc
    filter_upwards [hl (b * q.coeff t) (by nlinarith)] with i hi
    unfold normHeat
    rw [mul_comm (q.coeff t), ← div_div]
    exact (le_div_iff₀ hp).mpr hi
  · rw [heat_iff ht]
    refine ⟨?_, hs⟩
    intro hf τ hτ hτ'
    obtain ⟨c, hc, he⟩ := hx τ hτ hτ'
    exact Excess.necessary he hm (fun _ => cap_nonneg _ _) hc hf

theorem spectral_sharp (h : Flat U) (hE : 0 < E)
    (hx : ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∃ c : ℝ, 0 < c ∧ SpectralExcess U σ E τ c)
    (hs : SmallCracks U → Limit (scale U) (fun i => deficit (U i) σ E)
        (surfaceCoeff d σ / Real.sqrt E)) :
    SharpAt atTop (normSpectral U σ E) (surfaceCoeff d σ) (SmallCracks U) := by
  have hm := scale_pos h
  have hp := Real.sqrt_pos.mpr hE
  constructor
  · obtain ⟨c, hc, he⟩ := hx (1/4) (by norm_num) (by norm_num)
    intro b hb
    have hl := Excess.lower he hm (fun _ => cap_nonneg _ _) hc
    filter_upwards [hl (b / Real.sqrt E) ((div_lt_div_iff_of_pos_right hp).mpr hb)] with i hi
    unfold normSpectral
    rw [mul_div_assoc, mul_comm]
    exact (div_le_iff₀ hp).mp hi
  · rw [spectral_iff hE]
    refine ⟨?_, hs⟩
    intro hf τ hτ hτ'
    obtain ⟨c, hc, he⟩ := hx τ hτ hτ'
    exact Excess.necessary he hm (fun _ => cap_nonneg _ _) hc hf

end Moving
end Drum
end
