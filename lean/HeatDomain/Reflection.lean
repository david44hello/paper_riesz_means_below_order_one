-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compare with the reflected Gaussian even when the open set meets the plane.
module
public import HeatDomain.Barrier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Set

private def liftPositive (δ r : ℝ) : ℝ := Real.smoothTransition (r / δ + 1) * r + δ

private theorem lift_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 ≤ liftPositive δ r := by
  unfold liftPositive
  rcases le_total 0 r with hr | hr
  · exact add_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hr) hδ.le
  by_cases h : r ≤ -δ
  · have he : r / δ + 1 ≤ 0 := by
      have : r / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by simpa using h)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos he, zero_mul, zero_add]
    exact hδ.le
  have hl := mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one (r / δ + 1)) hr
  linarith

private theorem lift_agrees {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    liftPositive δ r = r + δ := by
  unfold liftPositive
  rw [Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg hr hδ.le)), one_mul]

private theorem lift_smooth (δ : ℝ) : ContDiff ℝ ∞ (liftPositive δ) :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).add contDiff_const)).mul
    contDiff_id).add contDiff_const

/-- A supersolution need only be nonnegative on the open set. Its initial value is tested
against smooth functions compactly supported there. -/
theorem kernel_le_solution (h : RegularData U) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t)
    (q : Space d → ℝ → ℝ)
    (hsmooth : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : Space d × ℝ => q p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)))
    (hpos : ∀ z ∈ U, ∀ s, 0 < s → 0 ≤ q z s)
    (hsuper : ∀ z ∈ U, ∀ s, 0 < s →
      laplaceBeltrami (𝓡 d) (fun w => q w s) z ≤ deriv (fun a => q z a) s)
    (hinit : ∀ φ : Space d → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Tendsto (fun a : ℝ => ∫ z, q z a * φ z) (𝓝[>] 0) (𝓝 (φ y))) :
    kernel U t x y ≤ q x t := by
  obtain ⟨χ, hχ, hχy⟩ := exists_domainSmoothCompact_bump_at (𝓡 d) h.opens (x₀ := y) hy
  have hspace (s : ℝ) (hs : 0 < s) : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun z => q z s) :=
    hsmooth.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) (fun z => ⟨mem_univ z, hs⟩)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let Q := fun z a => liftPositive δ (q z a)
  have he (z) (hz : z ∈ U) (a) (ha : 0 < a) : Q z a = q z a + δ :=
    lift_agrees hδ (hpos z hz a ha)
  rw [← he x hx t ht, ← one_mul (kernel U t x y)]
  refine kernel_comparison h hx ht χ hχy Q q 1 ?_ ?_ ?_ hspace ?_ ?_
  · exact (lift_smooth δ).contMDiff.comp_contMDiffOn hsmooth
  · exact fun s _ => ⟨∅, isCompact_empty, empty_subset _, fun z _ => lift_nonneg hδ _⟩
  · intro z hz s hs
    have hst : (fun a => Q z a) =ᶠ[𝓝 s] fun a => q z a + δ :=
      (eventually_gt_nhds hs).mono fun a ha => he z hz a ha
    have hsp : (fun w => Q w s) =ᶠ[𝓝 z] fun w => q w s + δ :=
      (h.isOpen.eventually_mem hz).mono fun w hw => he w hw s hs
    have hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun w => Q w s) :=
      ((lift_smooth δ).contMDiff.comp (hspace s hs)).of_le (by simp)
    rw [laplaceBeltrami_congr_of_eventuallyEq (𝓡 d) (hf z) hsp,
      (𝓡 d).laplaceBeltrami_add_const, hst.deriv_eq, deriv_add_const]
    exact hsuper z hz s hs
  · intro φ hφ hc hu
    rw [one_mul]
    exact hinit φ hφ hc hu
  · intro z a ha
    by_cases hz : z ∈ U
    · rw [he z hz a ha]
      exact (mul_le_of_le_one_left (hpos z hz a ha) (hχ z).2).trans (le_add_of_nonneg_right hδ.le)
    rw [χ.eq_zero_of_notMem (show z ∉ (h.opens : Set (Space d)) from hz), zero_mul]
    exact lift_nonneg hδ _

theorem free_slice_smooth (y : Space d) :
    ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : Space d × ℝ => heatKernel p.2 (p.1 - y)) (univ ×ˢ Ioi (0 : ℝ)) :=
  gaussian_smooth.comp ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk contMDiffOn_snd)
    fun p hp => ⟨⟨mem_univ p.1, mem_univ y⟩, hp.2⟩

theorem free_test_limit (y : Space d) (φ : Space d → ℝ) (hφ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun a : ℝ => ∫ z, heatKernel a (z - y) * φ z) (𝓝[>] 0) (𝓝 (φ y)) := by
  have h := gaussian_initial y φ hφ hc
  rw [flat_volume] at h
  have he (a : ℝ) (z : Space d) : heatKernel a (y - z) = heatKernel a (z - y) := by
    rw [← neg_sub z y, heatKernel_neg]
  simp_rw [he] at h
  exact h

theorem free_mul_integrable (y : Space d) (a : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun z => heatKernel a (z - y) * φ z) :=
  (((contDiff_heatKernel (k := 1) a).continuous.comp (continuous_id.sub continuous_const)).mul hφ
    ).integrable_of_hasCompactSupport hc.mul_left

/-- Image-pole comparison. The bisecting hyperplane can touch the boundary of the domain. -/
theorem kernel_le_image_bounded (h : RegularData U) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t)
    (hz : z ∉ U) (hside : ∀ w ∈ U, ‖w - y‖ ≤ ‖w - z‖) :
    kernel U t x y ≤ heatKernel t (x - y) - heatKernel t (x - z) := by
  refine kernel_le_solution h hx hy ht
    (fun w a => heatKernel a (w - y) - heatKernel a (w - z))
    ((free_slice_smooth y).sub (free_slice_smooth z)) ?_ ?_ ?_
  · intro w hw s hs
    refine sub_nonneg.mpr ?_
    rw [heatKernel_apply, heatKernel_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) (hside w hw) 2))
        (by positivity))) (by positivity)
  · intro w _ a ha
    have hc (v : Space d) : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun p => heatKernel a (p - v)) :=
      ((contDiff_heatKernel a).comp (contDiff_id.sub contDiff_const)).contMDiff
    have hd (v : Space d) : DifferentiableAt ℝ (fun s => heatKernel s (w - v)) a :=
      (hasDerivAt_heatKernel ha (w - v)).differentiableAt
    have htime := deriv_sub (hd y) (hd z)
    rw [gaussian_pde w y a ha, gaussian_pde w z a ha] at htime
    exact ((laplaceBeltrami_sub (𝓡 d) (hc y) (hc z) w).trans htime.symm).le
  · intro φ hφ hc hu
    have hl := (free_test_limit y φ hφ hc).sub (free_test_limit z φ hφ hc)
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hu h)), sub_zero] at hl
    refine hl.congr' (Eventually.of_forall fun a => ?_)
    simp_rw [sub_mul]
    exact (integral_sub (free_mul_integrable y a hφ.continuous hc)
      (free_mul_integrable z a hφ.continuous hc)).symm

end HeatDomain
