-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingGeometry

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Gaussian superlevel sets at positive thresholds are compact for open sets of positive finite volume. -/

def gauss (x y : Euc d) : ℝ := Real.exp (-(‖x-y‖^2)/(2*(1:ℝ)^2))

theorem gauss_bound (x y : Euc d) : ‖gauss x y‖ ≤ 1 := by
  unfold gauss
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (sq_nonneg _)) (by norm_num))

theorem gauss_tends (y : Euc d) :
    Tendsto (fun x => gauss x y) (cocompact (Euc d)) (𝓝 0) := by
  have hn : Tendsto (fun x => ‖x-y‖) (cocompact (Euc d)) atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [tendsto_atTop.1 tendsto_norm_cocompact_atTop (b + ‖y‖)] with x hx
    exact le_trans (le_sub_iff_add_le.mpr hx) (norm_sub_norm_le _ _)
  have h := ((tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp hn).atTop_div_const
    (by norm_num : 0 < 2*(1:ℝ)^2)
  unfold gauss
  simp_rw [neg_div]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

theorem gaussian_continuous {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    Continuous (gaussianAverage U 1) := by
  have hi : IntegrableOn (fun _ : Euc d => (1:ℝ)) U := integrableOn_const hU.2.2.ne
  have h : Continuous (fun x => ∫ y in U, gauss x y) :=
    continuous_of_dominated (fun x => Continuous.aestronglyMeasurable (by unfold gauss; fun_prop))
      (fun x => Eventually.of_forall (gauss_bound x)) hi
      (Eventually.of_forall fun y => by unfold gauss; fun_prop)
  exact h.div_const _

theorem gaussian_tends {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    Tendsto (gaussianAverage U 1) (cocompact (Euc d)) (𝓝 0) := by
  have hi : IntegrableOn (fun _ : Euc d => (1:ℝ)) U := integrableOn_const hU.2.2.ne
  have : (cocompact (Euc d)).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact]
    infer_instance
  have h : Tendsto (fun x => ∫ y in U, gauss x y) (cocompact (Euc d))
      (𝓝 (∫ _ in U, (0:ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun x => Continuous.aestronglyMeasurable (by unfold gauss; fun_prop))
      (Eventually.of_forall fun x => Eventually.of_forall (gauss_bound x)) hi
      (Eventually.of_forall gauss_tends)
  rw [integral_zero] at h
  unfold gaussianAverage
  simpa only [gauss, zero_div] using h.div_const ((Real.sqrt (2 * Real.pi) * 1)^d)

theorem compact_level {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {a : ℝ} (ha : 0 < a) :
    IsCompact {x | a ≤ gaussianAverage U 1 x} := by
  obtain ⟨C,hC,hs⟩ := mem_cocompact.mp ((gaussian_tends hU).eventually (gt_mem_nhds ha))
  exact hC.of_isClosed_subset (isClosed_le continuous_const (gaussian_continuous hU))
    fun x hx => Classical.byContradiction fun hn => (not_lt.mpr hx) (hs hn)

theorem compactCracks : CompactCracks d := by
  intro U hU τ hτ _
  exact (compact_level hU (show 0 < 1/2 + τ by linarith)).inter_left hU.1.isClosed_compl

theorem open_smoothSet {U : Set (Euc d)} (hU : IsFiniteVolOpen U) (a : ℝ) :
    IsOpen (smoothSet U a) := isOpen_lt continuous_const (gaussian_continuous hU)

theorem finite_smoothSet {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {a : ℝ} (ha : 0 ≤ a) :
    volume (smoothSet U a) < ⊤ :=
  finite_part (fun _ hx => le_of_lt (show 1/2 + a < _ from hx))
    (compact_level hU (show 0 < 1/2 + a by linarith)).measure_lt_top

end Moving
end Drum
end
