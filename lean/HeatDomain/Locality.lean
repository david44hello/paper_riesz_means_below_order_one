-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Prove an exponential locality estimate by a negative point source and cutoff.
module
public import HeatDomain.ExitCost
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Set Metric
variable {r : ℝ}

/-- A ball of twice the cutoff radius allows a compactly supported comparison
with a negative initial point mass. -/
theorem free_sub_cost_le_bounded (h : RegularData U) (ht : 0 < t) (hr : 0 < r)
    (hb : ball y (2*r) ⊆ U) (x : Space d) :
    heatKernel t (x-y) - exitCost d r t ≤ kernel U t x y := by
  have hcut : closedBall y r ⊆ U :=
    (closedBall_subset_ball (by linarith : r < 2*r)).trans hb
  by_cases hx : x ∈ U
  case neg =>
    have he : r ≤ ‖x - y‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_ge fun he => hx (hcut he)
    exact (sub_nonpos.mpr (heatKernel_le_exitCost h.dim hr ht he)).trans (kernel_nonneg _ _ _ _)
  let b : ContDiffBump y := ⟨r, (3/2)*r, hr, by linarith⟩
  have hsb : tsupport (b : Space d → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show (3/2)*r < 2*r by linarith)).trans hb
  let χ : DomainSmoothCompact (𝓡 d) h.opens :=
    DomainSmoothCompact.mk ⟨b,b.contDiff.contMDiff⟩ b.hasCompactSupport hsb
  have hχ (z) : χ z = b z :=
    congrFun (DomainSmoothCompact.coe_mk ⟨b, b.contDiff.contMDiff⟩ b.hasCompactSupport hsb) z
  have hχy : χ y = 1 := (hχ y).trans (b.one_of_mem_closedBall (mem_closedBall_self hr.le))
  let q := fun z a => exitCost d r a - heatKernel a (z-y)
  let g := fun z a => -heatKernel a (z-y)
  suffices hh : (-1:ℝ) * kernel U t x y ≤ q x t by
    unfold q at hh
    linarith
  refine kernel_comparison h hx ht χ hχy q g (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · have hc : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun p : Space d × ℝ => exitCost d r p.2) (univ ×ˢ Ioi (0 : ℝ)) :=
      (exitCost_smooth d r).contMDiffOn.comp contMDiffOn_snd (fun _ ha => ha.2)
    exact hc.sub (free_slice_smooth y)
  · intro a ha
    refine ⟨closedBall y r, isCompact_closedBall _ _, hcut, fun z hz => sub_nonneg.mpr ?_⟩
    apply heatKernel_le_exitCost h.dim hr ha
    rw [← dist_eq_norm]
    exact le_of_not_ge fun he => hz he
  · intro z _ a ha
    have hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun w => heatKernel a (w - y)) :=
      ((contDiff_heatKernel a).comp (contDiff_id.sub contDiff_const)).contMDiff
    have hc : DifferentiableAt ℝ (exitCost d r) a :=
      ((exitCost_smooth d r).contDiffAt (isOpen_Ioi.mem_nhds ha)).differentiableAt (by simp)
    have he := deriv_sub hc (hasDerivAt_heatKernel ha (z - y)).differentiableAt
    rw [gaussian_pde z y a ha] at he
    have hl := laplaceBeltrami_sub (𝓡 d) (contMDiff_const (c := exitCost d r a)) hf z
    rw [laplaceBeltrami_const] at hl
    exact hl.trans_le ((sub_le_sub (exitCost_deriv d r ha) le_rfl).trans_eq he.symm)
  · intro a _
    exact (((contDiff_heatKernel a).comp (contDiff_id.sub contDiff_const)).neg).contMDiff
  · intro φ hφ hc _
    have hi := (free_test_limit y φ hφ hc).neg
    simpa only [g, neg_mul, integral_neg, one_mul] using hi
  · intro z a ha
    rw [hχ]
    dsimp only [q,g]
    by_cases hz : z ∈ closedBall y r
    · rw [b.one_of_mem_closedBall hz, one_mul]
      linarith [exitCost_nonneg d r a]
    have he : r ≤ ‖z - y‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_ge fun hh => hz hh
    exact (mul_nonpos_of_nonneg_of_nonpos b.nonneg (neg_nonpos.mpr (heatKernel_pos ha _).le)).trans
      (sub_nonneg.mpr (heatKernel_le_exitCost h.dim hr ha he))

/-- Locality on arbitrary open sets. If one set contains the ball of radius 2r
about the pole, any larger kernel can exceed its kernel by at most exitCost. -/
theorem kernel_sub_le_exitCost (hd : 1 ≤ d) (ho : IsOpen U) (ht : 0 < t) (hr : 0 < r)
    (hb : ball y (2*r) ⊆ U) (V : Set (Space d)) (x : Space d) :
    kernel V t x y - kernel U t x y ≤ exitCost d r t := by
  have h : RegularData (ball y (2*r)) :=
    ⟨hd, isOpen_ball, isBounded_ball, y, mem_ball_self (by positivity)⟩
  have he := (free_sub_cost_le_bounded h ht hr (Set.Subset.refl _) x).trans (kernel_mono ho hb t x y)
  linarith [kernel_le_free V ht x y]

end HeatDomain
