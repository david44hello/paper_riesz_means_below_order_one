-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount
public import Drum.Proofs.GaussianShiftFourier
public import Drum.Proofs.GaussianShiftLaw

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical ProbabilityTheory

namespace GaussianShift
variable {d : ℕ}

/-! ### Exchanging the transverse average and the Fourier integral -/

def factor (t : ℝ) (ξ z : Euc d) := 2 * (1 - cos (2 * π * ⟪t • z, ξ⟫))

lemma factor_bound (t : ℝ) (ξ z : Euc d) : |factor t ξ z| ≤ 4 := by
  unfold factor
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (Real.abs_cos_le_one (2 * π * ⟪t • z, ξ⟫))).1,
    (abs_le.mp (Real.abs_cos_le_one (2 * π * ⟪t • z, ξ⟫))).2]

lemma factor_mean {e : Euc d} (he : ‖e‖ = 1) (t : ℝ) (ξ : Euc d) :
    (∫ z, factor t ξ z ∂law e) = 2 * ceK d (t * ceR e ξ) := by
  have hc : Integrable (fun z => cos (2 * π * ⟪t • z, ξ⟫)) (law e) :=
    cos_integrable (by fun_prop)
  unfold factor
  rw [integral_const_mul, integral_sub (integrable_const _) hc, cos_law he,
    integral_const, probReal_univ, one_smul]
  change 2 * (1 - (1 + symbol e ξ t)⁻¹) = 2 * (symbol e ξ t / (1 + symbol e ξ t))
  have hp : 0 < 1 + symbol e ξ t := add_pos_of_pos_of_nonneg one_pos (symbol_nonneg _ _ _)
  field_simp
  ring

theorem shift_average {U : Set (Euc d)} (ho : IsOpen U) (hf : volume U < ⊤)
    {e : Euc d} (he : ‖e‖ = 1) (t : ℝ) :
    Integrable (fun ξ => ceK d (t * ceR e ξ) * ‖ceP U ξ‖ ^ 2) ∧
    Integrable (fun z => shiftGap U (t • z)) (law e) ∧
    2 * ceB U e t = ∫ z, shiftGap U (t • z) ∂law e := by
  let F := fun ξ z : Euc d => factor t ξ z * ‖ceP U ξ‖ ^ 2
  have hj : Integrable (Function.uncurry F) (volume.prod (law e)) := by
    have hp := (ceP_integrable ho hf).comp_fst (law e)
    have hc : Continuous (fun p : Euc d × Euc d => factor t p.1 p.2) := by
      unfold factor
      fun_prop
    refine (hp.const_mul 4).mono' (hc.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    filter_upwards with p
    change ‖factor t p.1 p.2 * ‖ceP U p.1‖ ^ 2‖ ≤ 4 * ‖ceP U p.1‖ ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ceP U p.1‖)]
    exact mul_le_mul_of_nonneg_right (factor_bound _ _ _) (sq_nonneg _)
  have hleft : Integrable (fun ξ => ∫ z, F ξ z ∂law e) :=
    hj.integral_prod_left
  have hright : Integrable (fun z => ∫ ξ, F ξ z) (law e) :=
    hj.integral_prod_right
  have hξ (ξ) : (∫ z, F ξ z ∂law e) = 2 * (ceK d (t * ceR e ξ) * ‖ceP U ξ‖ ^ 2) := by
    unfold F
    rw [integral_mul_const, factor_mean he, mul_assoc]
  have hz (z) : (∫ ξ, F ξ z) = shiftGap U (t • z) := (gap_fourier ho hf _).symm
  refine ⟨?_, hright.congr (Eventually.of_forall hz), ?_⟩
  · refine (hleft.div_const 2).congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hξ, mul_div_cancel_left₀ _ two_ne_zero]
  · have h := integral_integral_swap hj
    simp_rw [hξ, hz, integral_const_mul] at h
    exact h

end GaussianShift

/-- Section 5. One law for each unit transverse normal works for every
finite-volume open set and every nonnegative scale. -/
theorem countGaussian_proof : CountGaussianInput := by
  intro d _hd e he
  exact ⟨GaussianShift.law e, inferInstance, GaussianShift.perpendicular he,
    (GaussianShift.moment he).1, (GaussianShift.moment he).2,
    fun _ ho hf t _ => GaussianShift.shift_average ho hf he t⟩

end Drum
end
