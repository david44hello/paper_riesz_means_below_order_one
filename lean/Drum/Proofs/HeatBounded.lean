-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatTangent

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier HeatDomain TauCeti TauCeti.Manifold PaperLib.RiemannianGeometry
open scoped Manifold
variable {d : ℕ} {U : Set (Euc d)} {t : ℝ}

/-- The pairing on a bounded open set is the whole-space integral with
the kernel zero off the set, for every real smooth test v. -/
theorem heat_pairing (h : RegularData U) (ht : 0 < t)
    (v : HeatDomain.testFunctions U)
    (e : HilbertOn U) (he : (e : Space d → ℝ) =ᵐ[baseMeasure U] v.val) :
    ⟪dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact t e, e⟫ =
      l2Inner v.val (applyHeat (heatKernelRows d U) t v.val) := by
  let μ := riemannianVolume (𝓡 d) (Space d)
  erw [L2.inner_def]
  have hz (x) (hx : x ∉ U) : v.val x = 0 := by
    by_contra hne
    exact hx (v.property.2.2 (subset_tsupport _ (Function.mem_support.mpr hne)))
  unfold applyHeat l2Inner heatKernelRows
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun x hx => by rw [hz x hx, zero_mul] : ∀ x ∉ U, v.val x *
      (∫ y, v.val y * kernel U t x y) = 0)]
  have hm : volume = μ := (flat_volume d).symm
  rw [hm]
  refine integral_congr_ae ?_
  filter_upwards [he, dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel
    (𝓡 d) h.rank h.opens h.nonempty h.compact ht e] with x hx hx'
  erw [RCLike.inner_apply, conj_trivial, hx, hx']
  refine congrArg (v.val x * ·) ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun y hy => by rw [hz y hy, zero_mul] : ∀ y ∉ U, v.val y * kernel U t x y = 0)]
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  erw [hy, kernel_eq_domain h, mul_comm]

theorem bounded_tangent (h : RegularData U) : HeatTangent U (heatKernelRows d U) := by
  intro t ht r f hf
  let v : HeatDomain.testFunctions U := ⟨f,hf⟩
  let a := embedTests h v
  let e := DomainH10.toLpRestrict (𝓡 d) h.opens a
  have he : (e : Space d → ℝ) =ᵐ[baseMeasure U] v.val := by
    have hcoe : (testsEquiv h v : Space d → ℝ) = v.val := asSmooth_coe h v
    rw [← hcoe]
    exact DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (testsEquiv h v)
  obtain ⟨b, eig, u, _, _, hn, _, hj, hweak, hr, _⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  let w := dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact t e
  have hw (i : ℕ) : ⟪b i,w⟫ = Real.exp (-t*eig i) * ⟪b i,e⟫ := by
    unfold w
    erw [inner_eigenbasis_dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact
      b eig hn hr ht.le e i, show -eig i * t = -t * eig i by ring]
  change Real.exp (-t*r) * ((1+t*r)*HeatDomain.mass v.val - t*HeatDomain.energy v.val) ≤
    l2Inner v.val (applyHeat (heatKernelRows d U) t v.val)
  rw [mass_embed h v, energy_embed h v, ← heat_pairing h ht v e he]
  exact tangent (J := DomainH10.toLpRestrict (𝓡 d) h.opens)
    (B := DomainH10.dirichletForm) (eig := eig) (u := u) (b := b)
    (energy_symm h) DomainH10.dirichletForm_self_nonneg hj hweak a w r ht hw

end HeatCore

end Drum
end
