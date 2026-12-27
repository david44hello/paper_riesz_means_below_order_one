-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - A monotone exponential majorant for the free kernel outside a ball.
module
public import HeatDomain.Reflection
import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Real
variable {r : ℝ}

/-- Cost at time t for a cut at distance r from the pole. -/
def exitCost (d : ℕ) (r t : ℝ) : ℝ :=
  ((d : ℝ) / (π * r ^ 2)) ^ ((d : ℝ) / 2) * exp (-(r ^ 2) / (8 * t))

theorem exitCost_nonneg (d : ℕ) (r t : ℝ) : 0 ≤ exitCost d r t := by
  unfold exitCost
  positivity

theorem heatKernel_le_exitCost (hd : 1 ≤ d) (hr : 0 < r) (ht : 0 < t) (hx : r ≤ ‖x‖) :
    heatKernel t x ≤ exitCost d r t := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have ha : 0 < 4 * π * t := by positivity
  have hb : 0 < (d : ℝ) / (π * r ^ 2) := by positivity
  have he : (4 * π * t * (d / (π * r ^ 2)))⁻¹ = r ^ 2 / (4 * d * t) := by
    field_simp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos ha hb))
  rw [Real.log_inv, Real.log_mul ha.ne' hb.ne', he] at hl
  have hf := mul_le_mul_of_nonneg_right hl (show 0 ≤ (d : ℝ) / 2 by positivity)
  have he' : r ^ 2 / (4 * d * t) * ((d : ℝ) / 2) = r ^ 2 / (8 * t) := by field_simp; norm_num
  have hs : r ^ 2 / (4 * t) ≤ ‖x‖ ^ 2 / (4 * t) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hx 2) (by positivity)
  rw [heatKernel_apply, exitCost, show Module.finrank ℝ (Space d) = d from finrank_euclideanSpace_fin,
    rpow_def_of_pos ha, rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have he'' : r ^ 2 / (4 * t) = 2 * (r ^ 2 / (8 * t)) := by ring
  rw [neg_div, neg_div, neg_div]
  rw [sub_mul, he'] at hf
  linarith

theorem exitCost_smooth (d : ℕ) (r : ℝ) :
    ContDiffOn ℝ ∞ (exitCost d r) (Set.Ioi 0) := by
  intro a ha
  have hp : 0 < a := ha
  exact (contDiffAt_const.mul (contDiffAt_const.div
    (contDiffAt_const.mul contDiffAt_id) (by positivity)).exp).contDiffWithinAt

theorem exitCost_deriv (d : ℕ) (r : ℝ) (ht : 0 < t) : 0 ≤ deriv (exitCost d r) t := by
  have hm : MonotoneOn (exitCost d r) (Set.Ioi 0) := by
    intro a ha b hb hab
    unfold exitCost
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    have h : 0 < a := ha
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hab (by norm_num))
  rw [← derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)]
  exact hm.derivWithin_nonneg

end HeatDomain
