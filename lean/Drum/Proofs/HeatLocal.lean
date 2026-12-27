-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatGlobal
public import Drum.Proofs.HeatInitial
public import Drum.Proofs.RearrangeDefs

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier HeatDomain TauCeti Metric Rearrange
variable {d : ℕ} {U : Set (Euc d)} {t : ℝ}

def radial (d : ℕ) (t r : ℝ) := (4 * Real.pi * t)^(-(d:ℝ)/2) * Real.exp (-r^2/(4*t))

lemma radial_decreases (d : ℕ) (ht : 0 < t) : AntitoneOn (radial d t) (Ici 0) := by
  intro a ha b _ hab
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
    (pow_le_pow_left₀ (show 0 ≤ a from ha) hab 2)) (by positivity))

lemma radial_eq (x y : Euc d) (t : ℝ) : radial d t (dist x y) = heatKernel t (x-y) := by
  simp [radial, heatKernel_apply, dist_eq_norm, Euc]

lemma cost_slope {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => exitCost d r t / t) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (r^2/8) (by positivity)
  simp only [Real.rpow_one] at h
  have h' := (h.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul
    (((d : ℝ) / (Real.pi * r ^ 2)) ^ ((d : ℝ) / 2))
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with t
  dsimp only [Function.comp_apply, exitCost]
  rw [show -(r ^ 2 / 8) * t⁻¹ = -(r ^ 2) / (8 * t) by ring]
  ring

lemma compare_local (hd : 2 ≤ d) (ho : IsOpen U) {f : Euc d → ℝ}
    (hc : Continuous f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    ∃ E : ℝ → ℝ, Tendsto (fun t => E t / t) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t : ℝ, 0 < t →
        |integralPair f (radial d t) - l2Inner f (applyHeat (heatKernelRows d U) t f)| ≤ E t := by
  obtain ⟨δ,hδ,hb⟩ := hk.isCompact.exists_thickening_subset_open ho hs
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  let D := fun p : Euc d × Euc d => ‖f p.1‖ * ‖f p.2‖
  have hi : Integrable f := hc.integrable_of_hasCompactSupport hk
  have hiD : Integrable D (volume.prod volume) := hi.norm.mul_prod hi.norm
  refine ⟨fun t => (∫ p, D p ∂volume.prod volume) * exitCost d r t, ?_, ?_⟩
  · simp only [mul_div_assoc]
    simpa using (cost_slope (d := d) hr).const_mul (∫ p, D p ∂volume.prod volume)
  intro t ht
  dsimp only
  let F := fun p : Euc d × Euc d => f p.1 * (f p.2 * radial d t (dist p.1 p.2))
  let M := (4 * Real.pi * t)^(-(d:ℝ)/2)
  have hiF : Integrable F (volume.prod volume) := by
    refine (hiD.mul_const M).mono' (Continuous.aestronglyMeasurable (by unfold F radial; fun_prop))
      (ae_of_all _ fun p => ?_)
    dsimp only [F,D]
    rw [norm_mul, norm_mul, ← mul_assoc,radial_eq, Real.norm_of_nonneg (heatKernel_pos ht _).le]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Euc, M] using heatKernel_le ht (p.1-p.2)) (by positivity)
  have hf : integralPair f (radial d t) = ∫ p, F p ∂volume.prod volume := by
    rw [integral_prod _ hiF]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]
    rw [integral_const_mul]
  have hip : Integrable (pair f U t) (volume.prod volume) :=
    (hiD.mul_const M).mono' (pair_meas hc ho ht).aestronglyMeasurable
      (ae_of_all _ (pair_bound U ht f))
  rw [hf, ← pair_integral hc hi ho ht, ← integral_sub hiF hip,
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hiD.mul_const (exitCost d r t))
    (ae_of_all _ fun p => ?_)
  rcases p with ⟨x,y⟩
  dsimp only [F,D,pair,kernelPair]
  by_cases hfy : f y = 0
  · simp [hfy]
  have hy : y ∈ tsupport f := subset_tsupport _ (Function.mem_support.mpr hfy)
  have hsub : Metric.ball y (2*r) ⊆ U := by
    rw [show 2*r = δ by unfold r;ring]
    intro z hz
    exact hb (mem_thickening_iff.mpr ⟨y,hy,hz⟩)
  have hreg : RegularData (Metric.ball y (2*r)) :=
    ⟨by omega, isOpen_ball, isBounded_ball, y, mem_ball_self (by positivity)⟩
  have hl := (free_sub_cost_le_bounded hreg ht hr Subset.rfl x).trans
    (kernel_mono ho hsub t x y)
  rw [← mul_sub, ← mul_sub, radial_eq, norm_mul,norm_mul,← mul_assoc,
    Real.norm_of_nonneg (sub_nonneg.mpr (kernel_le_free U ht x y))]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)

end HeatCore

end Drum
end
