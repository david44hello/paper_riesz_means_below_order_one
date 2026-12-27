-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Preserve the full ball radius in the lower estimate for a truncated half-space.
module
public import HeatDomain.Locality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Metric Set
variable {δ L : ℝ}

theorem exitCost_small (d : ℕ) (hL : 0 < L) :
    Tendsto (exitCost d L) (𝓝[>] 0) (𝓝 0) := by
  have hn : -(L ^ 2) / 8 < 0 := by exact div_neg_of_neg_of_pos (by simpa using pow_pos hL 2) (by norm_num)
  have he := Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hn)
  have h := he.const_mul (((d : ℝ) / (Real.pi * L ^ 2)) ^ ((d : ℝ) / 2))
  rw [mul_zero] at h
  refine h.congr (fun a => ?_)
  simp only [exitCost, Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
  ring_nf

theorem image_lower_bounded (h : RegularData U) (ht : 0 < t) (hL : 0 < L)
    (hx : x ∈ U) (hy : y ∈ U) (z : Space d)
    (hsub : ∀ w, dist w y < L → ‖w - y‖ < ‖w - z‖ → w ∈ U) :
    heatKernel t (x-y) - heatKernel t (x-z) - exitCost d L t ≤ kernel U t x y := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h.isOpen y hy
  let b : ContDiffBump y := ⟨r/3, r/2, by linarith, by linarith⟩
  have hsb : tsupport (b : Space d → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show r/2 < r by linarith)).trans hball
  let χ : DomainSmoothCompact (𝓡 d) h.opens :=
    DomainSmoothCompact.mk ⟨b,b.contDiff.contMDiff⟩ b.hasCompactSupport hsb
  have hχ (w) : χ w = b w :=
    congrFun (DomainSmoothCompact.coe_mk ⟨b, b.contDiff.contMDiff⟩ b.hasCompactSupport hsb) w
  have hχy : χ y = 1 := (hχ y).trans (b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let q := fun (w : Space d) (a : ℝ) =>
    exitCost d L a - (heatKernel a (w-y) - heatKernel a (w-z)) + ε
  let g := fun w a => -heatKernel a (w-y)
  have hsm : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : Space d × ℝ => q p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)) := by
    have hc : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun p : Space d × ℝ => exitCost d L p.2) (univ ×ˢ Ioi (0 : ℝ)) :=
      (exitCost_smooth d L).contMDiffOn.comp contMDiffOn_snd (fun _ ha => ha.2)
    exact (hc.sub ((free_slice_smooth y).sub (free_slice_smooth z))).add contMDiffOn_const
  suffices hh : (-1:ℝ) * kernel U t x y ≤ q x t by
    unfold q at hh
    linarith
  refine kernel_comparison_eventually h hx ht χ hχy q g (-1) hsm ?_ ?_ ?_ ?_ ?_
  · intro a ha
    let K := {w | q w a ≤ 0}
    have hK : IsClosed K := isClosed_le (hsm.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun w => ⟨mem_univ w, ha⟩)) continuous_const
    have hKU : K ⊆ U := by
      intro w hw
      change exitCost d L a - (heatKernel a (w-y) - heatKernel a (w-z)) + ε ≤ 0 at hw
      refine hsub w ?_ ?_
      · by_contra! hfar
        rw [dist_eq_norm] at hfar
        linarith [heatKernel_le_exitCost h.dim hL ha hfar, heatKernel_pos ha (w-z)]
      · by_contra! hside
        linarith [heatKernel_le_heatKernel_of_norm_le ha hside, exitCost_nonneg d L a]
    exact ⟨K, (h.bounded.subset hKU).isCompact_closure.of_isClosed_subset hK subset_closure,
      hKU, fun w hw => le_of_not_ge hw⟩
  · intro w _ a ha
    have hc : DifferentiableAt ℝ (exitCost d L) a :=
      ((exitCost_smooth d L).contDiffAt (isOpen_Ioi.mem_nhds ha)).differentiableAt (by simp)
    have hf (p : Space d) : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun v => heatKernel a (v - p)) :=
      ((contDiff_heatKernel a).comp (contDiff_id.sub contDiff_const)).contMDiff
    have hd (p : Space d) : DifferentiableAt ℝ (fun τ => heatKernel τ (w - p)) a :=
      (hasDerivAt_heatKernel ha (w - p)).differentiableAt
    have he := deriv_sub hc ((hd y).sub (hd z))
    rw [deriv_sub (hd y) (hd z), gaussian_pde w y a ha, gaussian_pde w z a ha] at he
    have hl := laplaceBeltrami_sub (𝓡 d) (contMDiff_const (c := exitCost d L a))
      ((hf y).sub (hf z)) w
    erw [laplaceBeltrami_const, laplaceBeltrami_sub (𝓡 d) (hf y) (hf z)] at hl
    unfold q
    rw [(𝓡 d).laplaceBeltrami_add_const, deriv_add_const]
    exact hl.trans_le ((sub_le_sub (exitCost_deriv d L ha) le_rfl).trans_eq he.symm)
  · intro a _
    exact (((contDiff_heatKernel a).comp (contDiff_id.sub contDiff_const)).neg).contMDiff
  · intro φ hφ hc _
    simpa only [g, neg_mul, integral_neg, one_mul] using (free_test_limit y φ hφ hc).neg
  · filter_upwards [self_mem_nhdsWithin, (exitCost_small d b.rIn_pos).eventually (gt_mem_nhds hε)]
      with a (ha : 0 < a) haε w
    rw [hχ]
    dsimp only [q,g]
    by_cases hw : w ∈ closedBall y b.rIn
    · rw [b.one_of_mem_closedBall hw, one_mul]
      linarith [exitCost_nonneg d L a, heatKernel_pos ha (w-z)]
    have he : b.rIn ≤ ‖w - y‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_ge fun hh => hw hh
    refine (mul_nonpos_of_nonneg_of_nonpos b.nonneg (neg_nonpos.mpr (heatKernel_pos ha _).le)).trans ?_
    linarith [heatKernel_le_exitCost h.dim b.rIn_pos ha he,
      exitCost_nonneg d L a, heatKernel_pos ha (w-z)]

theorem truncated_halfSpace (hd : 1 ≤ d) (ho : IsOpen U) (ht : 0 < t)
    (hδ : 0 < δ) (hL : 0 < L) (n : Space d) (hn : ‖n‖ = 1)
    (hb : ball x L ∩ {w | -δ < ⟪w-x,n⟫_ℝ} ⊆ U) :
    (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * (1 - Real.exp (-(δ ^ 2) / t)) -
      exitCost d L t ≤ kernel U t x x := by
  let V := ball x L ∩ {w | -δ < ⟪w-x,n⟫_ℝ}
  have hx : x ∈ V := ⟨mem_ball_self hL, by simpa using hδ⟩
  have h : RegularData V :=
    ⟨hd, isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop)),
      isBounded_ball.subset inter_subset_left, x, hx⟩
  let z := x - (2 * δ) • n
  have hsub (w) (hw : dist w x < L) (hs : ‖w - x‖ < ‖w - z‖) : w ∈ V := by
    have he := pow_lt_pow_left₀ hs (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [show w - z = (w-x) + (2*δ) • n by unfold z; abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, hn, Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ)] at he
    refine ⟨hw, show -δ < ⟪w-x,n⟫_ℝ from ?_⟩
    apply lt_of_mul_lt_mul_left _ hδ.le
    nlinarith
  have hh := (image_lower_bounded h ht hL hx hx z hsub).trans (kernel_mono ho hb t x x)
  have hdist : ‖x - z‖ = 2 * δ := by
    rw [show x - z = (2*δ) • n by unfold z; abel, norm_smul, hn,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ), mul_one]
  rw [heatKernel_apply, heatKernel_apply, hdist, sub_self, norm_zero,
    show -(2*δ)^2 / (4*t) = -(δ^2) / t by ring,
    show Module.finrank ℝ (Space d) = d from finrank_euclideanSpace_fin,
    show -(d:ℝ) / 2 = -((d:ℝ)/2) by ring, ← mul_sub] at hh
  simpa using hh

end HeatDomain
