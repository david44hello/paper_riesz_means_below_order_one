-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Semigroup

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Barrier
variable {d : ℕ}

abbrev Family (d : ℕ) := ℝ → Euc d → Euc d → ℝ

def applyHeat (K : Family d) (t : ℝ) (v : Euc d → ℝ) (x : Euc d) :=
  l2Inner v (K t x)

/-- Heat kernel properties for a single open set of finite volume. -/
structure KernelFacts (S : Set (Euc d)) (K : Family d) : Prop where
  nonneg : ∀ t : ℝ, 0 < t → ∀ x y, 0 ≤ K t x y
  bound : ∀ t : ℝ, 0 < t → ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, K t x y ≤ M
  symm : ∀ t : ℝ, 0 < t → ∀ x y, K t x y = K t y x
  meas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (K t))
  rows : ∀ t : ℝ, 0 < t → ∀ x, OnSet S (K t x) ∧ mass (K t x) = K (2*t) x x
  finite : ∀ t : ℝ, 0 < t → Integrable (fun x => K t x x)
  trace : ∀ t : ℝ, 0 < t → HasSum (fun j => Real.exp (-t * dirichletEig0 S j)) (∫ x, K t x x)
  compose : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x z, K (s+t) x z = ∫ y, K s x y * K t y z

/-- The tangent line to the convex exponential, tested on a function
from the core at an arbitrary spectral parameter. -/
def HeatTangent (S : Set (Euc d)) (K : Family d) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ r : ℝ, ∀ f ∈ testFunctions S,
    Real.exp (-t*r) * ((1 + t*r)*mass f - t*energy f) ≤ l2Inner f (applyHeat K t f)

/-- Almost-everywhere action on each member of an orthonormal basis. -/
def BasisAction (S : Set (Euc d)) (K : Family d) (v : ℕ → Euc d → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ i, applyHeat K t (v i) =ᵐ[volume]
    fun x => Real.exp (-t * dirichletEig0 S i) * v i x

/-- Interior convergence at continuity points. -/
def InitialValues (S : Set (Euc d)) (K : Family d) : Prop :=
  ∀ v, OnSet S v → ∀ x ∈ S, ContinuousAt v x →
    Tendsto (fun t => applyHeat K t v x) (𝓝[>] 0) (𝓝 (v x))

end Barrier

end Drum
end
