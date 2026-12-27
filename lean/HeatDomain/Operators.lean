-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Express the bounded heat semigroup and positive shifts using Lebesgue L².
module
public import HeatDomain.Trace

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

abbrev L2On (μ : Measure (Space d)) (U : Set (Space d)) := Lp ℝ 2 (μ.restrict U)

/-- Bounded Dirichlet heat flow, positive-shift resolvents and their weak Laplace identity.
The measure argument allows transport along the Euclidean volume equality. -/
structure Flow (μ : Measure (Space d)) (U : Set (Space d)) where
  heat : ℝ → L2On μ U →L[ℝ] L2On μ U
  resolvent : (a : ℝ) → 0 < a → L2On μ U →L[ℝ] L2On μ U
  initial : heat 0 = ContinuousLinearMap.id ℝ _
  at_zero : ∀ f, Tendsto (fun t => heat t f) (𝓝[≥] 0) (𝓝 f)
  compose : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ f, heat (s + t) f = heat s (heat t f)
  symm : ∀ t f g, ⟪heat t f, g⟫_ℝ = ⟪f, heat t g⟫_ℝ
  norm_le : ∀ t, ‖heat t‖ ≤ 1
  positive : ∀ {t}, 0 ≤ t → ∀ f : L2On μ U, 0 ≤ᵐ[μ.restrict U] (f : Space d → ℝ) →
    0 ≤ᵐ[μ.restrict U] (heat t f : Space d → ℝ)
  bounded : ∀ {t c}, 0 ≤ t → 0 ≤ c → ∀ f : L2On μ U, (∀ᵐ x ∂μ.restrict U, f x ≤ c) →
    ∀ᵐ x ∂μ.restrict U, heat t f x ≤ c
  represents : ∀ {t}, 0 < t → ∀ f : L2On μ U,
    (heat t f : Space d → ℝ) =ᵐ[μ.restrict U] fun x => ∫ y in U, kernel U t x y * f y ∂μ
  compact : ∀ a ha, IsCompactOperator (resolvent a ha)
  resolvent_positive : ∀ a ha, ∀ f : L2On μ U, 0 ≤ᵐ[μ.restrict U] (f : Space d → ℝ) →
    0 ≤ᵐ[μ.restrict U] (resolvent a ha f : Space d → ℝ)
  laplace : ∀ a ha f g,
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * ⟪heat t f, g⟫_ℝ) =
      ⟪resolvent a ha f, g⟫_ℝ

/-- No smooth boundary or connectedness assumption is needed. -/
def flow (h : RegularData U) : Flow volume U := by
  rw [← flat_volume d]
  refine {
    heat := dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact
    resolvent := fun _ ha => dirichletResolventL2 (𝓡 d) h.opens ha
    initial := dirichletHeatSemigroup_zero (𝓡 d) h.rank h.opens h.nonempty h.compact
    at_zero := tendsto_dirichletHeatSemigroup_zero (𝓡 d) h.rank h.opens h.nonempty h.compact
    compose := fun hs ht => dirichletHeatSemigroup_add (𝓡 d) h.rank h.opens h.nonempty h.compact hs ht
    symm := dirichletHeatSemigroup_symm (𝓡 d) h.rank h.opens h.nonempty h.compact
    norm_le := norm_dirichletHeatSemigroup_le_one (𝓡 d) h.rank h.opens h.nonempty h.compact
    positive := fun ht _ hf => dirichletHeatSemigroup_nonneg (𝓡 d) h.rank h.opens h.nonempty h.compact ht hf
    bounded := fun ht hc _ hf =>
      dirichletHeatSemigroup_le_const (𝓡 d) h.rank h.opens h.nonempty h.compact ht hc hf
    represents := ?_
    compact := fun _ ha => isCompactOperator_dirichletResolventL2 (I := 𝓡 d) (Ω := h.opens) h.compact ha
    resolvent_positive := fun _ ha _ hf => dirichletResolventL2_nonneg (𝓡 d) h.opens ha hf
    laplace := fun _ ha =>
      integral_exp_mul_inner_dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact ha
  }
  intro t ht f
  simp_rw [kernel_eq_domain h]
  exact dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty
    h.compact ht f

end HeatDomain
