-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionCutoff

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Trial

variable {d : ℕ}

def kinetic (p : Euc d) := (2 * Real.pi * ‖p‖) ^ 2
def sea (d : ℕ) (E : ℝ) := {p : Euc d | kinetic p < E}
def states (d : ℕ) (E : ℝ) := weylConst 0 d * E ^ ((d:ℝ)/2)

def SeaIdentities : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ E : ℝ, 0 < E →
    IsOpen (sea d E) ∧ volume (sea d E) < ⊤ ∧ vol (sea d E) = states d E ∧
    IntegrableOn (fun p => E - kinetic p) (sea d E) ∧
    (∫ p in sea d E, E - kinetic p) = Projection.L d E

def CutFirstMoment : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k σ : ℝ, 0 < k → 1 ≤ σ →
    Integrable (fun x => states d (k^2*x)) (Projection.cut d k σ) ∧
    (∫ x, states d (k^2*x) ∂Projection.cut d k σ) = 6 * timeScale d σ k

/-- The classical spectral expansion on the real smooth form core.
The two Parseval identities are for norm and Dirichlet energy. -/
def Expansion (U : Set (Euc d)) (φ : ℕ → Euc d → ℝ) : Prop :=
  (∀ j, MemLp (φ j) 2 ∧ mass (φ j) = 1) ∧
  ∀ w ∈ testFunctions U,
    HasSum (fun j => l2Inner (φ j) w ^ 2) (mass w) ∧
    HasSum (fun j => dirichletEig0 U j * l2Inner (φ j) w ^ 2) (energy w)

def DirichletExpansion : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∃ φ : ℕ → Euc d → ℝ, Expansion U φ

def wave (g w : Euc d → ℝ) (p : Euc d) : ℝ :=
  ‖FourierTransform.fourier (fun x => ((g x * w x : ℝ) : ℂ)) p‖ ^ 2

/-- The momentum shift of a real test, split into sine and cosine components. -/
def Modulation : Prop :=
  ∀ {d : ℕ} {U : Set (Euc d)} {φ : ℕ → Euc d → ℝ}, Expansion U φ →
    ∀ w ∈ testFunctions U, ∀ p : Euc d,
      HasSum (fun j => wave (φ j) w p) (mass w) ∧
      HasSum (fun j => dirichletEig0 U j * wave (φ j) w p) (energy w + kinetic p * mass w)

/-- Smooth compactly supported tests bounded in absolute value by one approximate the clipped mass with controlled energy. -/
def ClipApproximation : Prop :=
  ∀ {d : ℕ} {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ v ∈ testFunctions U, ∀ z : ℝ, 0 < z →
      ∃ w : ℕ → Euc d → ℝ, (∀ n, w n ∈ testFunctions U ∧
        (∀ x, |w n x| ≤ 1) ∧ energy (w n) ≤ (1 + z) * energy v) ∧
        Tendsto (fun n => mass (w n)) atTop (𝓝 (∫ x in U, clipSq z (v x)))

end Trial

end Drum
end
