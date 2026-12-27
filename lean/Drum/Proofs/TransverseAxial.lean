-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseCauchy

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem slice_count (h : FreeEnds) (core : CountCoreDensity)
    (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U)
    (A : CountSlice d m) (hA : A.Good v) :
    (∫ t in (0 : ℝ)..A.b, A.signal t) -
      (∫ t in (0 : ℝ)..A.b, negativeTrace (A.H t)) ≤ π * strictCount U 1 := by
  obtain ⟨n, hn, hp⟩ := h A.R hA.hR A.L A.b hA.hb hA.cont hA.symm
  have hn' : (n : ℝ) ≤ strictCount U 1 := by exact_mod_cast lc8_trial core hd hU hv A hA hn
  rw [← intervalIntegral.integral_sub hA.it hA.ik]
  exact (intervalIntegral.integral_mono_on hA.hb.le (hA.it.sub hA.ik) hA.ip
    (A.phase_le hA)).trans (hp.trans (mul_le_mul_of_nonneg_left hn' Real.pi_pos.le))

theorem raw (h : FreeEnds) (hf : TransverseFourierInput) (core : CountCoreDensity)
    (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) (i : Fin d) :
    (∫ x in U, countBulk v x) - countVariationFactor d * (∫ x in U, variation i v x) ≤
      (strictCount U 1 : ℝ) / weylConst 0 d := by
  have hw := weylConst_pos le_rfl d
  rw [le_div_iff₀ hw]
  by_contra! hh
  let ε := π * (((∫ x in U, countBulk v x) -
    countVariationFactor d * (∫ x in U, variation i v x)) * weylConst 0 d - strictCount U 1) / 3
  have hε : 0 < ε := div_pos (mul_pos Real.pi_pos (sub_pos.mpr hh)) (by norm_num)
  obtain ⟨m, A, -, hA, ht, he⟩ := hf hd hU v hv i ε hε
  have hs := slice_count h core hd hU hv A hA
  unfold ε at hε ht he
  linarith only [hε, ht, he, hs]

def rhs (d : ℕ) (X E T : ℝ) :=
  c ^ 2 * (X + (d : ℝ) * E + 3 / 2 * √X * √((d : ℝ) ^ 2 * T / normalizer d))

theorem axial_unit (h : FreeEnds) (hf : TransverseFourierInput) (core : CountCoreDensity)
    (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) (i : Fin d) :
    vol U - (strictCount U 1 : ℝ) / weylConst 0 d ≤
      rhs d (error U v) (energy v) (energy v - mass (pd i v)) := by
  have hvp : 0 ≤ ∫ x in U, variation i v x := integral_nonneg fun _ => Real.sqrt_nonneg _
  have ht := transverse_nonneg hv i
  have he := mul_le_mul (factor_le hd) (integral_variation hU hv i) hvp (by positivity)
  rw [rhs, Real.sqrt_div (mul_nonneg (sq_nonneg _) ht), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg d)]
  rw [show 3 / 4 * ((d : ℝ) / √(normalizer d)) *
      (2 * c ^ 2 * (√(error U v) * √(energy v - mass (pd i v)))) =
    c ^ 2 * (3 / 2 * √(error U v) *
      ((d : ℝ) * √(energy v - mass (pd i v)) / √(normalizer d))) by ring] at he
  linarith only [he, integral_bulk hU hv, raw h hf core hd hU hv i]

private theorem rhs_dilate (d : ℕ) {q X E T : ℝ} (hq : 0 < q)  :
    rhs d (q ^ d * X) (q⁻¹ ^ 2 * (q ^ d * E)) (q⁻¹ ^ 2 * (q ^ d * T)) =
      q ^ d * rhs d X (E / q ^ 2) (T / q ^ 2) := by
  unfold rhs
  rw [show (d : ℝ) ^ 2 * (q⁻¹ ^ 2 * (q ^ d * T)) / normalizer d =
      q ^ d * ((d : ℝ) ^ 2 * (T / q ^ 2) / normalizer d) by ring,
    Real.sqrt_mul (pow_nonneg hq.le d), Real.sqrt_mul (pow_nonneg hq.le d)]
  have hs := Real.sq_sqrt (pow_nonneg hq.le d)
  rw [show q⁻¹ ^ 2 * (q ^ d * E) = q ^ d * (E / q ^ 2) by ring]
  linear_combination c ^ 2 * (3 / 2) * √X * √((d : ℝ) ^ 2 * (T / q ^ 2) / normalizer d) * hs


theorem axial_dilate (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) (i : Fin d)
    {q : ℝ} (hq : 0 < q) :
    ∃ w ∈ testFunctions (dilateSet q U),
      rhs d (error (dilateSet q U) w) (energy w) (energy w - mass (pd i w)) =
        q ^ d * rhs d (error U v) (energy v / q ^ 2) ((energy v - mass (pd i v)) / q ^ 2) := by
  let g := fun x : Euc d => q⁻¹ • x
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) g := (contDiff_const (c := q⁻¹)).smul contDiff_id
  let e : Euc d ≃ₜ Euc d :=
    { toFun := g, invFun := fun x => q • x
      left_inv := fun x => smul_inv_smul₀ hq.ne' x
      right_inv := fun x => inv_smul_smul₀ hq.ne' x
      continuous_toFun := hg.continuous
      continuous_invFun := by fun_prop }
  refine ⟨v ∘ g, ⟨hv.1.comp hg, hv.2.1.comp_homeomorph e,
    fun x hx => hv.2.2 (tsupport_comp_subset_preimage v hg.continuous hx)⟩, ?_⟩
  have hdil (f : Euc d → ℝ) : (∫ x, f (g x)) = q ^ d * ∫ x, f x := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d)) f hq.le
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
    exact h
  have herr : error (dilateSet q U) (v ∘ g) = q ^ d * error U v := by
    have hi := hdil (U.indicator (fun x => (1 - v x) ^ 2))
    have he : (fun x => U.indicator (fun y => (1 - v y) ^ 2) (g x)) =
        (dilateSet q U).indicator (fun x => (1 - (v ∘ g) x) ^ 2) := by
      funext x
      by_cases hx : q⁻¹ • x ∈ U <;> simp [Set.indicator, dilateSet, g, hx]
    rw [he, integral_indicator (dilate_open hU hq).1.measurableSet,
      integral_indicator hU.1.measurableSet] at hi
    exact hi
  have hp (j : Fin d) (x : Euc d) : (pd j (v ∘ g) x) ^ 2 = q⁻¹ ^ 2 * (pd j v (g x)) ^ 2 := by
    have hfd : fderiv ℝ (fun y => v (q⁻¹ • y)) x = q⁻¹ • fderiv ℝ v (q⁻¹ • x) :=
      fderiv_comp_smul q⁻¹
    change (fderiv ℝ (fun y => v (q⁻¹ • y)) x (EuclideanSpace.single j 1)) ^ 2 = _
    rw [hfd]
    change (q⁻¹ * pd j v (g x)) ^ 2 = _
    rw [mul_pow]
  have hgrad (x : Euc d) : gradSq (v ∘ g) x = q⁻¹ ^ 2 * gradSq v (g x) := by
    unfold gradSq; simp_rw [hp, Finset.mul_sum]
  have he : energy (v ∘ g) = q⁻¹ ^ 2 * (q ^ d * energy v) := by
    unfold energy; simp_rw [hgrad]; rw [integral_const_mul, hdil]
  have hm : mass (pd i (v ∘ g)) = q⁻¹ ^ 2 * (q ^ d * mass (pd i v)) := by
    unfold mass; simp_rw [hp]; rw [integral_const_mul, hdil (fun x => (pd i v x) ^ 2)]
  rw [herr, he, hm, ← mul_sub, ← mul_sub, rhs_dilate d hq]

end Transverse

open Transverse in
/-- Section 8 with the axis fixed before choosing the scale. -/
theorem signedAxial_of_fourier (h : FreeEnds) (hf : TransverseFourierInput)
    (core : CountCoreDensity) : SignedAxialEstimate := by
  intro d hd U hU v hv i q hq
  obtain ⟨w, hw, he⟩ := axial_dilate hU hv i hq
  obtain ⟨hV, hn, -⟩ := strictCount_cost_dilate hq hU hv
  have ha := axial_unit h hf core hd hV hw i
  rw [he, hn, vol_dilateSet hq] at ha
  apply le_of_mul_le_mul_left _ (pow_pos hq d)
  rw [mul_sub, show q ^ d * ((strictCount U (q ^ 2) : ℝ) / (weylConst 0 d * q ^ d)) =
    (strictCount U (q ^ 2) : ℝ) / weylConst 0 d by
      rw [← div_div, mul_div_cancel₀ _ (pow_pos hq d).ne']]
  unfold rhs normalizer error c at ha
  rwa [← mul_div_assoc, ← mul_div_assoc, div_right_comm _ (q ^ 2)] at ha
end Drum
end
