-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Allow comparison at sufficiently small initial times for truncated reflected kernels.
module
public import HeatDomain.Trace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Set

/-- A local supersolution can dominate an initial point mass of either sign.
The cutoff permits an initial bound on smooth compact data instead of distributions. -/
theorem kernel_comparison_eventually (h : RegularData U) (hx : x ∈ U) (ht : 0 < t)
    (χ : DomainSmoothCompact (𝓡 d) h.opens) (hχ : χ y = 1)
    (q r : Space d → ℝ → ℝ) (c : ℝ)
    (hsmooth : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : Space d × ℝ => q p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)))
    (hpos : ∀ s, 0 < s → ∃ K : Set (Space d), IsCompact K ∧ K ⊆ U ∧ ∀ z ∉ K, 0 ≤ q z s)
    (hsuper : ∀ z ∈ U, ∀ s, 0 < s →
      laplaceBeltrami (𝓡 d) (fun w => q w s) z ≤ deriv (fun a => q z a) s)
    (hr : ∀ s, 0 < s → ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun w => r w s))
    (hinit : ∀ φ : Space d → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Tendsto (fun a : ℝ => ∫ z, r z a * φ z) (𝓝[>] 0) (𝓝 (c * φ y)))
    (hle : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z, χ z * r z a ≤ q z a) :
    c * kernel U t x y ≤ q x t := by
  let Ω := h.opens
  let p := domainHeatKernel (𝓡 d) h.rank Ω h.nonempty h.compact
  let φ : Space d → ℝ := fun w => p x w t * χ w
  have hφ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ := by
    intro z
    by_cases hz : z ∈ U
    · have hp : ContMDiffAt (𝓡 d) 𝓘(ℝ) ∞ (fun w => p x w t) z :=
        ((contMDiffOn_domainHeatKernel (𝓡 d) h.rank Ω h.nonempty h.compact).contMDiffAt
          (((Ω.isOpen.prod Ω.isOpen).prod isOpen_Ioi).mem_nhds
            (show ((x,z),t) ∈ (((Ω : Set (Space d)) ×ˢ (Ω : Set (Space d))) ×ˢ Ioi (0:ℝ)) from ⟨⟨hx, hz⟩, ht⟩))).comp z
          ((contMDiffAt_const.prodMk contMDiffAt_id).prodMk contMDiffAt_const)
      exact hp.mul χ.contMDiff.contMDiffAt
    have hz' : z ∉ tsupport (χ : Space d → ℝ) := fun hz' => hz (χ.tsupport_subset hz')
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (χ : Space d → ℝ)).isOpen_compl.mem_nhds hz'] with w hw
    dsimp only [φ]
    rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  have hφs : tsupport φ ⊆ U := tsupport_mul_subset_right.trans χ.tsupport_subset
  have hi := hinit φ hφ χ.hasCompactSupport.mul_left hφs
  have hi' : φ y = kernel U t x y := by
    rw [kernel_eq_domain h]
    simp only [φ, hχ, mul_one]
    rfl
  rw [hi'] at hi
  have hcont : ContinuousAt (fun a => q x a) t :=
    (hsmooth.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show (x,t) ∈ univ ×ˢ Ioi (0:ℝ) from ⟨mem_univ x, ht⟩))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have htend : Tendsto (fun a : ℝ => t + a) (𝓝[>] 0) (𝓝 t) := by
    simpa using ((continuous_const_add t).continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine le_of_tendsto_of_tendsto hi (hcont.tendsto.comp htend) ?_
  filter_upwards [self_mem_nhdsWithin, hle] with a (ha : 0 < a) ha₀
  let f : DomainSmoothCompact (𝓡 d) Ω :=
    DomainSmoothCompact.mk ⟨fun z => χ z * r z a, χ.contMDiff.mul (hr a ha)⟩
      χ.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans χ.tsupport_subset)
  have hf (z) : f z = χ z * r z a :=
    congrFun (DomainSmoothCompact.coe_mk ⟨fun w => χ w * r w a, χ.contMDiff.mul (hr a ha)⟩ _ _) z
  let F := DomainH10.toLpRestrict (𝓡 d) Ω (DomainH10.ofSmoothCompact f)
  let μ := riemannianVolume (𝓡 d) (Space d)
  have hcmp := dirichletHeatSemigroup_le_of_heat_supersolution_on (𝓡 d) h.rank Ω
    h.nonempty h.compact hsmooth hpos hsuper ha f (fun z => (hf z).trans_le (ha₀ z)) ht
  have hae : (fun w => ∫ z in U, p w z t * F z ∂μ) ≤ᵐ[μ.restrict U] fun w => q w (t + a) := by
    filter_upwards [dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel (𝓡 d) h.rank Ω
      h.nonempty h.compact ht F, hcmp] with w hw hw'
    exact hw.symm.trans_le hw'
  have hc : ContinuousOn (fun w => q w (t + a)) U :=
    hsmooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z _ => ⟨mem_univ z, add_pos ht ha⟩)
  have hpt := (continuousOn_integral_domainHeatKernel_mul (𝓡 d) h.rank Ω h.nonempty h.compact
    ht F).le_of_ae_le Ω.isOpen hc hae x hx
  refine le_trans (le_of_eq ?_) hpt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun z hz => by simp [φ, χ.eq_zero_of_notMem (show z ∉ (h.opens : Set (Space d)) from hz)])]
  rw [← flat_volume d]
  refine integral_congr_ae ?_
  filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq f] with z hz
  change r z a * (p x z t * χ z) = p x z t * F z
  have he : F z = f z := hz
  rw [he, hf]
  ring

theorem kernel_comparison (h : RegularData U) (hx : x ∈ U) (ht : 0 < t)
    (χ : DomainSmoothCompact (𝓡 d) h.opens) (hχ : χ y = 1)
    (q r : Space d → ℝ → ℝ) (c : ℝ)
    (hsmooth : ContMDiffOn ((𝓡 d).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : Space d × ℝ => q p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)))
    (hpos : ∀ s, 0 < s → ∃ K : Set (Space d), IsCompact K ∧ K ⊆ U ∧ ∀ z ∉ K, 0 ≤ q z s)
    (hsuper : ∀ z ∈ U, ∀ s, 0 < s →
      laplaceBeltrami (𝓡 d) (fun w => q w s) z ≤ deriv (fun a => q z a) s)
    (hr : ∀ s, 0 < s → ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun w => r w s))
    (hinit : ∀ φ : Space d → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Tendsto (fun a : ℝ => ∫ z, r z a * φ z) (𝓝[>] 0) (𝓝 (c * φ y)))
    (hle : ∀ z a, 0 < a → χ z * r z a ≤ q z a) :
    c * kernel U t x y ≤ q x t := by
  exact kernel_comparison_eventually h hx ht χ hχ q r c hsmooth hpos hsuper hr hinit
    (eventually_mem_nhdsWithin.mono fun a ha z => hle z a ha)

end HeatDomain
