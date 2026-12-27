-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SharedEvolution
public import Drum.Proofs.HeatFacts
public import HeatDomain.Operators
public import HeatDomain.Locality

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier
variable {d : ℕ} {U : Set (Euc d)} {t : ℝ}


open TauCeti HeatDomain Metric
open scoped Convolution

lemma exit_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (exitCost d r) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hu := hinv.const_mul_atTop (by positivity : 0 < r^2/8)
  have hex := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
  have h := hex.const_mul (((d : ℝ) / (Real.pi * r ^ 2)) ^ ((d : ℝ) / 2))
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply,exitCost]
  congr 2
  ring

lemma free_mass (x : Euc d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => ∫ y in Metric.ball x r, heatKernel t (x-y)) (𝓝[>] 0) (𝓝 1) := by
  let f : Euc d → ℝ := (Metric.ball x r).indicator fun _ => (1:ℝ)
  have hm : Measurable f := measurable_const.indicator measurableSet_ball
  have hb : ∀ᵐ y, ‖f y‖ ≤ 1 := by
    filter_upwards with y
    by_cases hy : y ∈ Metric.ball x r <;> simp [f,hy]
  have hc : ContinuousAt f x := by
    apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [ball_mem_nhds x hr] with y hy
    simp [f,hy]
  have hi := tendsto_heatKernel_convolution hm.aestronglyMeasurable hb hc
  have ht : Tendsto (fun t : ℝ => (t, x)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  rw [show f x = 1 by simp [f,hr]] at hi
  refine (hi.comp ht).congr' (Eventually.of_forall fun t => ?_)
  change (heatKernel t ⋆ f) x = ∫ y in Metric.ball x r, heatKernel t (x-y)
  rw [MeasureTheory.convolution_lsmul_swap, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Metric.ball x r <;> simp [f,hy]

theorem on_ball (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (x : Euc d) (hx : x ∈ U) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun t => ∫ y in Metric.ball x r, kernel U t x y) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hU.1 x hx
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  have hb' : Metric.ball x (2*a) ⊆ U := by rwa [show 2 * a = δ by unfold a; ring]
  have hreg : RegularData (Metric.ball x (2*a)) :=
    ⟨by omega, isOpen_ball, isBounded_ball, x, mem_ball_self (by positivity)⟩
  have h0 := free_mass x hr
  have h1 := h0.sub ((exit_zero (d := d) ha).const_mul (volume.real (Metric.ball x r)))
  rw [mul_zero,sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hh := (free_integrable ht x).integrableOn (s := Metric.ball x r)
    have he : IntegrableOn (fun _ : Euc d => exitCost d a t) (Metric.ball x r) :=
      integrableOn_const measure_ball_lt_top.ne
    have hi := (kernel_integrable hU.1 ht x).integrableOn (s := Metric.ball x r)
    have h := integral_mono (hh.sub he) hi (fun y => by
      have h := (free_sub_cost_le_bounded hreg ht ha Subset.rfl y).trans
        (kernel_mono hU.1 hb' t y x)
      rw [kernel_symm U t y x] at h
      simpa only [Pi.sub_apply, heatKernel_apply, norm_sub_rev y x] using h)
    simp only [Pi.sub_apply] at h
    rw [integral_sub hh he, setIntegral_const, smul_eq_mul] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact integral_mono (kernel_integrable hU.1 ht x).integrableOn
      (free_integrable ht x).integrableOn (kernel_le_free U ht x)

theorem tail (hd : 2 ≤ d) (U : Set (Euc d)) (r : ℝ) (hr : 0 < r) :
    ∃ M : ℝ → ℝ, Tendsto M (𝓝[>] 0) (𝓝 0) ∧
      ∀ t : ℝ, 0 < t → ∀ x y, r ≤ ‖x-y‖ → kernel U t x y ≤ M t :=
  ⟨exitCost d r, exit_zero hr, fun t ht x y h =>
    (kernel_le_free U ht x y).trans (heatKernel_le_exitCost (by omega) hr ht h)⟩

end HeatCore

end Drum
end
