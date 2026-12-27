-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileIBP

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Unit polar direction, with a fixed value at zero. -/

def unit (hd : 1 ≤ d) (x : Euc d) : Euc d :=
  if x = 0 then axis ⟨0,hd⟩ else ‖x‖⁻¹ • x

theorem norm_unit (hd : 1 ≤ d) (x : Euc d) : ‖unit hd x‖ = 1 := by
  unfold unit
  split
  · exact axis_norm _
  · rename_i h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem smul_unit (hd : 1 ≤ d) (x : Euc d) : ‖x‖ • unit hd x = x := by
  unfold unit
  split
  · subst x; simp
  · rename_i h; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

theorem unit_meas (hd : 1 ≤ d) : Measurable (unit hd) := by
  unfold unit
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

theorem unit_at (hd : 1 ≤ d) {n : Euc d} (hn : ‖n‖ = 1) :
    ContinuousAt (unit hd) n ∧ unit hd n = n := by
  have hne := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  constructor
  · refine ContinuousAt.congr (f := fun x : Euc d => ‖x‖⁻¹ • x) (by fun_prop (disch := simp [hn])) ?_
    filter_upwards [eventually_ne_nhds hne] with x hx
    simp [unit,hx]
  · simp [unit,hne,hn]

def normal (hd : 1 ≤ d) (v : Euc d → ℝ) (y : Euc d) := unit hd (grad v y)

variable {U : Set (Euc d)} {v : Euc d → ℝ}

theorem field_rewrite (hd : 1 ≤ d) (ho : IsOpen U) (v : Euc d → ℝ) (y : Euc d) :
    ‖grad v y‖ * field U y (normal hd v y) = ∫ x in U, G (x-y) * ⟪x-y,grad v y⟫ := by
  rw [field, ← integral_const_mul, ← integral_indicator ho.measurableSet,
    ← integral_add_left_eq_self (fun x => U.indicator
      (fun a => G (a-y) * ⟪a-y,grad v y⟫) x) y]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro z
  have h : ‖grad v y‖ * ⟪z,normal hd v y⟫ = ⟪z,grad v y⟫ := by
    rw [← real_inner_smul_right,normal,smul_unit]
  by_cases hz : y+z ∈ U
  · simp only [ind,Set.indicator_of_mem hz,add_sub_cancel_left,mul_one]
    rw [mul_left_comm,h]
  · simp [ind,hz]

theorem field_product (hU : IsFiniteVolOpen U) (hv : Trial v) :
    Integrable (Function.uncurry fun y x => G (x-y) * ⟪x-y,grad v y⟫)
      (volume.prod (volume.restrict U)) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.2.2⟩
  have hg := G_cont (d:=d)
  have hc := grad_cont hv
  refine ((hv.grad_int.norm.const_mul 2).comp_fst _).mono'
    (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
  refine Eventually.of_forall ?_
  rintro ⟨y,x⟩
  simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,abs_of_pos (G_pos _)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (G_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G_linear _) (norm_nonneg _)

theorem field_average (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hv : Trial v) :
    Integrable (fun y => ‖grad v y‖ * field U y (normal hd v y)) ∧
    (∫ y, ‖grad v y‖ * field U y (normal hd v y)) =
      -(∫ x in U, ∫ y, lapG (x-y) * v y) := by
  simp_rw [field_rewrite hd hU.1]
  have hi := field_product hU hv
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall (ibp_point hv))

end Profile
end Drum
end
