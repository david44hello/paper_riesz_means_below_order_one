-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileOverlap

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Averaged orientation and the normalized error measure. -/

def Approximate (U : ℕ → Set (Euc d)) (v : ℕ → Euc d → ℝ) : Prop :=
  (∀ i, Trial (v i)) ∧ Limit (scale U) (fun i => error (U i) (v i)) 0 ∧
    Limit (scale U) (fun i => perimeter (v i)) 1

def oriented (hd : 1 ≤ d) (U : Set (Euc d)) (v : Euc d → ℝ) (y : Euc d) :=
  ‖grad v y‖ * flaw U y (normal hd v y)

theorem oriented_int (hd : 1 ≤ d) {U : Set (Euc d)} {v : Euc d → ℝ}
    (hU : IsFiniteVolOpen U) (hv : Trial v) :
    Integrable (oriented hd U v) := by
  unfold oriented flaw
  simp_rw [mul_sub]
  exact (hv.grad_int.norm.mul_const _).sub (field_average hd hU hv).1

theorem oriented_estimate (hd : 1 ≤ d) (hp : Projections d) {U : Set (Euc d)} {v : Euc d → ℝ}
    (hU : IsFiniteVolOpen U) (hv : Trial v) :
    (∫ y, oriented hd U v y) ≤ perimeter v * phi 0 -
      (∫ z, lapG z * shiftGap U z) / 2 + (∫ z : Euc d, |lapG z|) * error U v := by
  have hi := (weighted_overlap hp.2.1 hU hv.smooth.continuous.measurable
    (fun x => by rw [abs_of_nonneg (hv.range x).1]; exact (hv.range x).2)).2
  have herr := (abs_le.mp (weighted_error hp.2.1 hU hv)).2
  unfold oriented flaw perimeter
  simp_rw [mul_sub]
  rw [integral_sub (hv.grad_int.norm.mul_const _) (field_average hd hU hv).1,
    integral_mul_const, (field_average hd hU hv).2, ← hi, weighted_gap hp.2.1 hU,
    hp.2.2.2.1,zero_mul]
  linarith

theorem orientation (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d)
    {U : ℕ → Set (Euc d)} {v : ℕ → Euc d → ℝ}
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (hv : Approximate U v) :
    Limit (scale U) (fun i => ∫ y, oriented hd (U i) (v i) y) 0 := by
  have H := ((hv.2.2.mul_const (phi 0)).sub ((hr U hU hf).2.div_const 2)).add
    (hv.2.1.const_mul (∫ z : Euc d, |lapG z|))
  rw [show 1 * phi 0 - 2 * phi 0 / 2 + (∫ z : Euc d, |lapG z|) * 0 = 0 by ring] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards [scale_pos hf] with i hi
    exact div_nonneg (integral_nonneg fun y => mul_nonneg (norm_nonneg _)
      (flaw_nonneg hp (hU i).1 (norm_unit hd _) y)) hi.le
  · filter_upwards [scale_pos hf] with i hi
    exact (div_le_div_of_nonneg_right (oriented_estimate hd hp (hU i) (hv.1 i)) hi.le).trans_eq
      (by ring)

end Profile
end Drum
end
