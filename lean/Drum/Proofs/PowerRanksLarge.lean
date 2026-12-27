-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksSmall
public import Drum.Proofs.PowerRanksQuadrature

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

def I (d : ℕ) (a : ℝ) := ∫ t in (0 : ℝ)..(1 - a * h d), t ^ ((d : ℝ) / 2) / (1 - t)

theorem h_eq (d : ℕ) : h d = ((d : ℝ) / 2 + 1)⁻¹ := by
  unfold h; field_simp

/-- For the cutoff at 1 - h, simply bound the denominator from below by h.
Bernoulli's inequality then gives 1/2, sufficient without the logarithmic estimate. -/
theorem I_one (hd : 2 ≤ d) : I d 1 ≤ 1 / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let p := (d : ℝ) / 2 + 1
  have hp : 1 ≤ p := by unfold p; linarith
  have hp0 : 0 < p := by linarith
  have hh := h_pos d
  have hz : 0 < 1 - h d := by linarith [h_le hd]
  have h1 : p * h d = 1 := by rw [h_eq, mul_inv_cancel₀ hp0.ne']
  have he : (1 - h d) ^ p ≤ 1 / 2 := by
    have ht : 2 ≤ (1 + h d) ^ p := by
      linarith [one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ h d) hp]
    have hu := mul_le_mul_of_nonneg_right ht (show 0 ≤ (1 - h d) ^ p by positivity)
    rw [← Real.mul_rpow (by positivity) hz.le] at hu
    have hw := Real.rpow_le_one (mul_nonneg (by positivity : 0 ≤ 1 + h d) hz.le)
      (by nlinarith [sq_nonneg (h d)]) hp0.le
    linarith only [hu, hw]
  unfold I
  rw [one_mul]
  have hc : Continuous (fun t : ℝ => t ^ ((d : ℝ) / 2)) := continuous_id.rpow_const fun _ => Or.inr (by positivity)
  have hi : IntervalIntegrable (fun t => t ^ ((d : ℝ) / 2) / (1 - t)) volume 0 (1 - h d) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.le]
    exact hc.continuousOn.div (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ne_of_gt (by have := ht.2; linarith)
  refine (intervalIntegral.integral_mono_on hz.le hi
    ((hc.div_const (h d)).intervalIntegrable _ _) ?_).trans ?_
  · intro t ht
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.1 _) hh (by linarith [ht.2])
  · rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < (d : ℝ) / 2)),
      Real.zero_rpow hp0.ne', sub_zero, div_div, h1, div_one]
    exact he

theorem I_tenth (hlog : LogCap) (hd : 2 ≤ d) : I d (1/10) ≤ 1.934 + 0.234 * h d := by
  unfold I
  rw [show 1 / 10 * h d = h d / 10 by ring, h_eq]
  exact (hlog d hd).le

private theorem b_ge {σ r : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ < 1)
    (hr : 0 < r) (hr' : r ≤ 1 / 20) : 1 ≤ σ * r ^ (σ - 1) := by
  have hs0 : 0 < σ := by linarith
  have hl : Real.log r ≤ -2 := by
    apply (Real.log_le_iff_le_exp hr).mpr
    rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← one_div]
    exact hr'.trans (one_div_le_one_div_of_le (by positivity) (by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]))
  rw [Real.rpow_def_of_pos hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hs0.le)
  have ht := mul_le_mul_of_nonpos_right hl (show σ - 1 ≤ 0 by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left ht hs0.le,
    mul_nonneg (show 0 ≤ 2 * σ - 1 by linarith) (sub_nonneg.mpr hs'.le)]

private theorem C_le (hd : 2 ≤ d) : countConstant d ≤ 57.3 - 22 * h d := by
  have hh := h_le hd
  have he : 2 * (d : ℝ) / (d + 2) = 2 * (1 - h d) := by unfold h; field_simp; ring
  rw [countConstant, he]
  have ht : Real.sqrt (2 * (1 - h d)) ≤ (45.3 - 22 * h d) / 32 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (h d), h_pos d]
  linarith

private theorem blanchi_count (hb : Blanchi) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {Y : ℝ} (hy : 0.9 ≤ Y) (hX : X U = Y * (1 + 6 * Y)) (ha : Y ≤ A U) :
    ∀ t ∈ Ioo (0 : ℝ) 1, -(6 * (1 + 6 * Y) / 19 * A U / h d) ≤ countGap U t := by
  intro t ht
  have hh := h_pos d
  have he : M U ≤ (1 + 6 * Y) * A U / h d := by
    rw [le_div_iff₀ hh]
    unfold X at hX
    linarith only [hX, mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + 6 * Y by linarith)]
  have ht' := Real.rpow_le_one ht.1.le ht.2.le (show 0 ≤ (d : ℝ) / 2 by positivity)
  have hm := mul_le_of_le_one_right (M_pos hU).le ht'
  change _ ≤ M U * t ^ ((d : ℝ) / 2) - _
  have hb' : (dirichletCount U t : ℝ) ≤ 25 / 19 * M U * t ^ ((d : ℝ) / 2) := hb hd hU ht.1
  rw [show 6 * (1 + 6 * Y) / 19 * A U / h d = 6 / 19 * ((1 + 6 * Y) * A U / h d) by ring]
  linarith only [hb', hm, he]

private theorem regular_count (hcount : CountError) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (ha : 0 ≤ A U) :
    ∀ t ∈ Ioo (0 : ℝ) 1, -(countConstant d * A U / h d) ≤ countGap U t := by
  intro t ht
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he := Real.rpow_le_one ht.1.le ht.2.le (show 0 ≤ ((d : ℝ) - 1) / 2 by linarith)
  have hh := h_pos d
  have hc : 0 ≤ countConstant d := by unfold countConstant; positivity
  refine le_trans ?_ ((hcount hd).2 hU ht.1 ht.2.le)
  have hi := mul_le_of_le_one_right (show 0 ≤ countConstant d * A U / h d by positivity) he
  rw [A, weyl_one] at hi ⊢
  field_simp at hi ⊢
  linarith only [hi]


private theorem cap_test (cap : CappedGap) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ < 1)
    {Y a D K J : ℝ} (hy : 0.9 ≤ Y) (hA : Y ≤ A U)
    (ha : 0 < a) (ha' : a * h d < 1) (hD : 0 ≤ D)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, -(D * A U / h d) ≤ countGap U t)
    (hK : 0 < K) (hK' : K ≤ σ * (a * h d) ^ (σ - 1))
    (hJ : 0 ≤ J) (hJ' : 7 * I d a + a * D * (20/19) ≤ J)
    (ht : 0.525 < K * Y * (1 - J / 20)) :
    0 < G U σ := by
  have hh := h_pos d
  have hσ : 0 < σ := by linarith
  have hY : 0 < Y := by linarith
  have hA0 := hY.trans_le hA
  have hr : 0 < a * h d := by positivity
  have hu := cap hd hU hσ hs' (sub_pos.mpr ha') (sub_lt_self _ hr) (by positivity) hc
  rw [sub_sub_cancel] at hu
  change σ * (a * h d) ^ (σ - 1) * A U * (1 - 7 * (1 - σ) * I d a) -
    D * A U / h d * (1 - σ) * (a * h d) ^ σ ≤ _ at hu
  have he : (a * h d) ^ σ = (a * h d) ^ (σ - 1) * (a * h d) := by
    rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  have hfact : σ * (a * h d) ^ (σ - 1) * A U *
      (1 - (1 - σ) * (7 * I d a + a * D / σ)) ≤ weylConst σ d * freq U σ 1 := by
    rw [he] at hu
    refine le_trans (le_of_eq ?_) hu
    field_simp
    ring
  have hb : 7 * I d a + a * D / σ ≤ J := by
    have h1 : a * D / σ ≤ a * D * (20 / 19) := by
      rw [div_le_iff₀ hσ]
      nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ha.le hD)]
    linarith
  have ht' : 1 - J / 20 ≤ 1 - (1 - σ) * (7 * I d a + a * D / σ) := by
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs'.le), mul_le_mul_of_nonneg_right hs hJ]
  have hpos := pos_of_mul_pos_right (lt_trans (by norm_num : (0 : ℝ) < 0.525) ht)
    (mul_nonneg hK.le hY.le)
  have hl := mul_le_mul (mul_le_mul hK' hA hY.le (by positivity)) ht' hpos.le (by positivity)
  linarith only [ht, hl, hfact, quadrature hd hU hs hs'.le]

theorem large_ranges (heat : HeatComparison) (hcount : CountError)
    (cap : CappedGap) (hlog : LogCap) (iso : Cheeger) (hb : Blanchi)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 6 ≤ X U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) : 0 < G U σ := by
  obtain ⟨Y, hy, hX, hA⟩ := large_parameter heat iso hd hU hx
  rcases hs'.eq_or_lt with rfl | hs'
  · linarith [G_one hd hU]
  have hh := h_pos d
  have hh' := h_le hd
  have hc := blanchi_count hb hd hU hy hX hA
  have hD : 0 ≤ 6 * (1 + 6 * Y) / 19 := by linarith
  rcases le_total Y 4 with h4 | h4
  · refine cap_test cap hd hU hs hs' hy hA (a := 1) (K := 19/20)
      (J := 7 / 2 + 120 * (1 + 6 * Y) / 361)
      zero_lt_one (by linarith) hD hc (by norm_num) ?_ (by linarith) ?_ ?_
    · have hr := Real.rpow_le_rpow_of_exponent_ge hh (by linarith : h d ≤ 1)
        (show σ - 1 ≤ 0 by linarith)
      rw [Real.rpow_zero] at hr
      rw [one_mul]
      exact hs.trans (le_mul_of_one_le_right (by linarith) hr)
    · linarith only [I_one hd]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h4)]
  have hk := b_ge hs hs' (show 0 < 1/10 * h d by positivity) (by linarith)
  have hi := I_tenth hlog hd
  rcases le_total Y 25 with h25 | h25
  · refine cap_test cap hd hU hs hs' hy hA (a := 1/10) (K := 1)
      (J := 7 * 2.051 + 12 * (1 + 6 * Y) / 361)
      (by norm_num) (by linarith) hD hc zero_lt_one hk (by linarith) ?_ ?_
    · linarith only [hi, hh']
    · nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h25)]
  · have hc' := regular_count hcount hd hU (by linarith : 0 ≤ A U)
    refine cap_test cap hd hU hs hs' hy hA (a := 1/10) (K := 1) (J := 19.57)
      (by norm_num) (by linarith) (by unfold countConstant; positivity)
      hc' zero_lt_one hk (by norm_num) ?_ ?_
    · linarith only [hi, C_le hd, hh]
    · linarith only [h25]

end PowerRanks
end Drum
end
