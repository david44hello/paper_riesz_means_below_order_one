-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Derive pointwise composition from the two public spectral expansions.
module
public import PaperLib.Geometry.Riemannian.HeatKernel.DomainHeatKernel

@[expose] public noncomputable section
open Bundle Filter MeasureTheory TopologicalSpace TauCeti PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace HeatDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise Chapman–Kolmogorov identity for the Dirichlet heat kernel
on a nonempty precompact open domain, at two positive times. -/
theorem integral_domainHeatKernel_mul_domainHeatKernel
    (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x z : M} (hx : x ∈ (Ω : Set M)) (hz : z ∈ (Ω : Set M))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ y in (Ω : Set M),
        domainHeatKernel I hdim Ω hne hΩ x y s *
          domainHeatKernel I hdim Ω hne hΩ y z t ∂riemannianVolume I M) =
      domainHeatKernel I hdim Ω hne hΩ x z (s + t) := by
  obtain ⟨b, eig, _, φ, _, _, _, _, _, _, _, _, _, hkern, hint, _⟩ :=
    exists_eigenbasis_domainHeatKernel I hdim Ω hne hΩ
  have hm := memLp_domainHeatKernel_right I hdim Ω hne hΩ hz ht
  let F := hm.toLp (fun y ↦ domainHeatKernel I hdim Ω hne hΩ z y t)
  have hF : (F : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      fun y ↦ domainHeatKernel I hdim Ω hne hΩ z y t :=
    hm.coeFn_toLp
  -- Compute the Fourier coefficients of the kernel section at z.
  have hcoeff (k : ℕ) :
      ⟪b k, F⟫_ℝ = Real.exp (-eig k * t) * φ k z := by
    have hinner : ⟪b k, F⟫_ℝ =
        ∫ y in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ z y t * b k y
            ∂riemannianVolume I M := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF] with y hy
      rw [RCLike.inner_apply, conj_trivial, hy]
    rw [hinner, (hint (b k) ht z hz).2]
    have hterm (j : ℕ) :
        Real.exp (-eig j * t) * ⟪b j, b k⟫_ℝ * φ j z =
          if j = k then Real.exp (-eig k * t) * φ k z else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal j k]
      split_ifs with h
      · subst j
        simp
      · simp
    simp_rw [hterm]
    exact (hasSum_ite_eq k (Real.exp (-eig k * t) * φ k z)).tsum_eq
  calc
    _ = ∫ y in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ x y s * F y
            ∂riemannianVolume I M := by
      refine integral_congr_ae ?_
      filter_upwards [hF] with y hy
      rw [hy, domainHeatKernel_symm I hdim Ω hne hΩ y z t]
    _ = domainHeatKernel I hdim Ω hne hΩ x z (s + t) := by
      rw [(hint F hs x hx).2, (hkern x hx z hz (add_pos hs ht)).2]
      congr 1
      ext k
      rw [hcoeff k, mul_add, Real.exp_add]
      ring
end HeatDomain
