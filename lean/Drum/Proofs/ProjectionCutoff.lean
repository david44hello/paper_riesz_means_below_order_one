-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionBeta

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Cutoffs with their normalization absorbed in a finite measure

We integrate the unnormalized two-block identity. The measure of the
cutoff x thus has to be multiplied by L(d,k²x) to give a probability. -/

def L (d : ℕ) (E : ℝ) := weylConst 1 d * E ^ ((d:ℝ)/2+1)
def shape (d : ℕ) := (d:ℝ)/2 + 2
def normal (d : ℕ) (k σ : ℝ) :=
  weylConst σ d * (k ^ 2) ^ ((d:ℝ)/2 + σ)

theorem Lpos (d : ℕ) {E : ℝ} (h : 0 < E) : 0 < L d E :=
  mul_pos (weylConst_pos zero_le_one d) (Real.rpow_pos_of_pos h _)

theorem shapeBound (d : ℕ) : 1 ≤ shape d := by
  unfold shape
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem normalPos (d : ℕ) (hk : 0 < k) (hs : 1 ≤ σ) : 0 < normal d k σ :=
  mul_pos (weylConst_pos (zero_le_one.trans hs) d) (Real.rpow_pos_of_pos (by positivity) _)

def scaled (ν : Measure ℝ) (w : ℝ → ℝ) :=
  ν.withDensity (fun x => ENNReal.ofReal (w x))

theorem scaledInt {ν : Measure ℝ} {w : ℝ → ℝ} (hm : Measurable w)
    (hn : ∀ᵐ x ∂ν, 0 ≤ w x) (g : ℝ → ℝ) :
    (∫ x, g x ∂scaled ν w) = ∫ x, w x * g x ∂ν := by
  rw [scaled, integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

def cutWeight (d : ℕ) (k s x : ℝ) :=
  (1-x) ^ (s-1) / (L d (k^2) * B (shape d) s)

def cut (d : ℕ) (k σ : ℝ) : Measure ℝ :=
  if σ = 1 then scaled (Measure.dirac 1) (fun _ => (L d (k^2))⁻¹)
  else scaled unitμ (cutWeight d k (σ-1))

theorem cutFinite (d : ℕ) (k : ℝ) (hσ : 1 ≤ σ) : IsFiniteMeasure (cut d k σ) := by
  unfold cut
  split_ifs with he
  · exact isFiniteMeasure_withDensity_ofReal (integrable_const _).hasFiniteIntegral
  · have hi : IntervalIntegrable (fun x : ℝ => (1-x) ^ (σ-1-1)) volume 0 1 := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
        (r := σ-1-1) (by linarith [hσ.lt_of_ne (Ne.symm he)])
      simpa using h.comp_sub_left 1
    have hj : Integrable (cutWeight d k (σ-1)) unitμ :=
      Integrable.div_const ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi) _
    exact isFiniteMeasure_withDensity_ofReal hj.hasFiniteIntegral

theorem cutSupport (d : ℕ) (k σ : ℝ) :
    ∀ᵐ x ∂cut d k σ, x ∈ Ioc (0 : ℝ) 1 := by
  unfold cut scaled
  split_ifs
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_dirac_iff measurableSet_Ioc).mpr ⟨zero_lt_one, le_rfl⟩
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ⟨hx.1, hx.2.le⟩

theorem cutOne (d : ℕ) (hk : 0 < k) (g : ℝ → ℝ) :
    (∫ x, g x ∂cut d k 1) = g 1 / L d (k^2) := by
  have hl := Lpos d (sq_pos_of_pos hk)
  rw [cut, ite_eq_left rfl, scaledInt measurable_const
    (Eventually.of_forall fun _ => (inv_pos.mpr hl).le), integral_dirac, div_eq_inv_mul]

theorem cutMore (d : ℕ) (hk : 0 < k) (hσ : 1 < σ) (g : ℝ → ℝ) :
    (∫ x, g x ∂cut d k σ) = (∫ x, (1-x) ^ (σ-1-1) * g x ∂unitμ) /
      (L d (k^2) * B (shape d) (σ-1)) := by
  have hl := Lpos d (sq_pos_of_pos hk)
  have hb := Bpos (zero_lt_one.trans_le (shapeBound d)) (sub_pos.mpr hσ)
  rw [cut, ite_eq_right hσ.ne', scaledInt (by unfold cutWeight; fun_prop), ← integral_div]
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold cutWeight; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (mul_pos hl hb).le

theorem cutWeighted (d : ℕ) (hk : 0 < k) (hσ : 1 < σ) (g : ℝ → ℝ) :
    (∫ x, L d (k^2*x) * g x ∂cut d k σ) =
      (∫ x, weight (shape d) (σ-1) x * g x ∂unitμ) / B (shape d) (σ-1) := by
  have hl := Lpos d (sq_pos_of_pos hk)
  rw [cutMore d hk hσ]
  have h : (∫ x, (1-x) ^ (σ-1-1) * (L d (k^2*x) * g x) ∂unitμ) =
      L d (k^2) * ∫ x, weight (shape d) (σ-1) x * g x ∂unitμ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold L shape weight
    rw [Real.mul_rpow (sq_nonneg k) hx.1.le, show (d:ℝ)/2+2-1 = d/2+1 by ring]
    ring
  rw [h, mul_div_mul_left _ _ hl.ne']

theorem cutMass (d : ℕ) (hk : 0 < k) (hσ : 1 ≤ σ) :
    (∫ x, L d (k^2*x) ∂cut d k σ) = 1 := by
  have hl := Lpos d (sq_pos_of_pos hk)
  rcases hσ.eq_or_lt with he | h
  · subst σ
    rw [cutOne d hk, mul_one, div_self hl.ne']
  · have hp := zero_lt_one.trans_le (shapeBound d)
    have hs := sub_pos.mpr h
    simpa only [mul_one, weightIntegral hp hs, div_self (Bpos hp hs).ne'] using
      cutWeighted d hk h (fun _ => 1)

theorem cutMultiplier (hd : 1 ≤ d) (hk : 0 < k) (hσ : 1 ≤ σ) (r : ℝ) :
    (∫ x, L d (k^2*x) * multiplier d (r / (k * Real.sqrt x)) ∂cut d k σ) =
      multiplier ((d:ℝ) + 2*σ-2) (r/k) := by
  have hl := Lpos d (sq_pos_of_pos hk)
  rcases hσ.eq_or_lt with he | h
  · subst σ
    rw [cutOne d hk, mul_one, Real.sqrt_one, mul_one,
      show (d:ℝ) + 2*1-2 = d by ring, mul_comm, mul_div_cancel_right₀ _ hl.ne']
  · have hp := zero_lt_one.trans_le (shapeBound d)
    have hs := sub_pos.mpr h
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [cutWeighted d hk h]
    have hm := multiplierAverage hd' hs (r/k)
    simp only [div_div, mul_sub, mul_one, ← add_sub_assoc] at hm
    unfold shape at hp ⊢
    rw [hm, mul_comm, mul_div_cancel_right₀ _ (Bpos hp hs).ne']

theorem cutScalar {E z : ℝ} (hE : 0 < E) (hz : 0 ≤ z) (hσ : 1 < σ) :
    (∫ x, (1-x) ^ (σ-1-1) * max (E*x-z) 0 ∂unitμ) =
      E * (max (E-z) 0 / E) ^ σ * B 2 (σ-1) := by
  have hs : 0 < σ := by linarith
  by_cases hl : z < E
  · let r := z / E
    have hr : 0 ≤ r := div_nonneg hz hE.le
    have ht : r < 1 := (div_lt_one hE).mpr hl
    let F := fun x : ℝ => (1-x) ^ (σ-1-1) * (E*x-z)
    have h1 : (∫ x, (1-x) ^ (σ-1-1) * max (E*x-z) 0 ∂unitμ) =
        ∫ x in Ioo 0 1, (Ioi r).indicator F x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      by_cases hx : r < x
      · rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr (by
          rw [mul_comm]
          exact ((div_lt_iff₀ hE).mp hx).le))]
      · rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (by
          rw [mul_comm]
          exact (le_div_iff₀ hE).mp (le_of_not_gt hx))), mul_zero]
    have h2 : Ioo 0 1 ∩ Ioi r = Ioo r 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr.trans_lt h.1, h.2⟩, h.1⟩⟩
    have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := 1-r) F r
    rw [add_zero, add_sub_cancel] at h3
    rw [h1, setIntegral_indicator measurableSet_Ioi, h2, ← intervalEq ht.le, ← h3]
    calc
      _ = E * ∫ y in (0:ℝ)..1-r, y ^ ((2:ℝ)-1) * (1-r-y) ^ (σ-1-1) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        have he : E * r = z := mul_div_cancel₀ _ hE.ne'
        dsimp only [F]
        rw [← sub_sub, mul_add, he, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one]
        ring
      _ = _ := by
        rw [betaScaled (sub_pos.mpr ht) (by norm_num) (sub_pos.mpr hσ),
          show 2 + (σ-1) - 1 = σ by ring, max_eq_left (sub_nonneg.mpr hl.le),
          sub_div, div_self hE.ne']
        unfold B r
        ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hl)), zero_div,
      Real.zero_rpow hs.ne', mul_zero, zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [max_eq_right (show E*x-z ≤ 0 by nlinarith [hx.2]), mul_zero]
    rfl

theorem cutGamma (d : ℕ) (hσ : 1 < σ) :
    weylConst σ d * B 2 (σ-1) = weylConst 1 d * B (shape d) (σ-1) := by
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + σ)
  have h2 := Real.Gamma_pos_of_pos (zero_lt_one.trans_le (shapeBound d))
  unfold B weylConst
  rw [show (2:ℝ)+(σ-1) = 1+σ by ring, show (1:ℝ)+1 = 2 by ring,
    show 2 + (d:ℝ)/2 = shape d by unfold shape; ring,
    show shape d + (σ-1) = 1 + σ + (d:ℝ)/2 by unfold shape; ring]
  field_simp

theorem cutEigen (d : ℕ) (hk : 0 < k) (hσ : 1 ≤ σ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x, max (k^2*x-z) 0 ∂cut d k σ) = max (k^2-z) 0 ^ σ / normal d k σ := by
  rcases hσ.eq_or_lt with he | h
  · subst σ
    rw [cutOne d hk, mul_one, Real.rpow_one]
    rfl
  · have he := sq_pos_of_pos hk
    have hn := normalPos d hk h.le
    have hl := Lpos d he
    have hb := Bpos (zero_lt_one.trans_le (shapeBound d)) (sub_pos.mpr h)
    rw [cutMore d hk h, cutScalar he hz h, Real.div_rpow (le_max_right _ _) he.le,
      div_eq_div_iff (mul_pos hl hb).ne' hn.ne']
    unfold normal L
    rw [Real.rpow_add he, Real.rpow_add he, Real.rpow_one]
    have ht := Real.rpow_pos_of_pos he σ
    field_simp
    linear_combination (max (k^2-z) 0 ^ σ) * cutGamma d h

def trace (U : Set (Euc d)) (S : Finset ℕ) (E : ℝ) :=
  ∑ j ∈ S, max (E - dirichletEig0 U j) 0

def index (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (k : ℝ) :=
  (finite_spectrum hd hU (k^2)).toFinset

theorem traceInt (U : Set (Euc d)) (S : Finset ℕ) (k : ℝ) (hσ : 1 ≤ σ) :
    Integrable (fun x => trace U S (k^2*x)) (cut d k σ) := by
  let _ := cutFinite d k hσ
  apply integrable_finsetSum
  intro i _
  refine (integrable_const (k^2)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [cutSupport d k σ] with x hx
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by nlinarith [dirichletEig0_nonneg U i, hx.2,
    mul_le_of_le_one_right (sq_nonneg k) hx.2]) (sq_nonneg k)

theorem cutTrace (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hσ : 1 ≤ σ) :
    (∫ x, trace U (index hd hU k) (k^2*x) ∂cut d k σ) =
      rieszMean σ U (k^2) / normal d k σ := by
  let _ := cutFinite d k hσ
  have hne : U ≠ ∅ := by
    intro he
    have h := hU.2.1
    rw [he, measure_empty] at h
    exact lt_irrefl _ h
  have hi (j : ℕ) : Integrable (fun x => max (k^2*x-dirichletEig0 U j) 0) (cut d k σ) := by
    simpa only [trace, Finset.sum_singleton] using traceInt U {j} k hσ
  rw [rieszMean, ite_eq_right hne, tsum_eq_sum (s := index hd hU k)]
  · unfold trace
    rw [integral_finsetSum _ (fun j _ => hi j), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => cutEigen d hk hσ (dirichletEig0_nonneg U i)
  · intro j hj
    have hlt : k^2 < dirichletEig0 U j :=
      lt_of_not_ge fun h => hj ((finite_spectrum hd hU _).mem_toFinset.mpr h)
    rw [max_eq_right (sub_nonpos.mpr hlt.le), Real.zero_rpow (by linarith : σ ≠ 0)]

theorem Lint (d : ℕ) (hk : 0 < k) (hσ : 1 ≤ σ) :
    Integrable (fun x => L d (k^2*x)) (cut d k σ) :=
  Integrable.of_integral_ne_zero ((cutMass d hk hσ).trans_ne one_ne_zero)

theorem cutGap (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hσ : 1 ≤ σ) :
    (∫ x, L d (k^2*x) * vol U - trace U (index hd hU k) (k^2*x) ∂cut d k σ) =
      freq U σ k := by
  rw [integral_sub ((Lint d hk hσ).mul_const _) (traceInt _ _ _ hσ), integral_mul_const,
    cutMass d hk hσ, one_mul, cutTrace hd hU hk hσ, freq_eq_deficit U σ hk, deficit,
    riesz, ite_eq_right (by linarith : σ ≠ 0)]
  rfl

end Projection

end Drum
end
