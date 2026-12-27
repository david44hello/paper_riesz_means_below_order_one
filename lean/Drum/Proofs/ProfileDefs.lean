-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingLevels

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! A2 inputs separated for independent verification. We can keep the smooth
approximants instead of taking a coarea level, as the errors in signed
translation differences are bounded by twice the approximation error. -/

def ind (U : Set (Euc d)) := U.indicator (fun _ => (1:ℝ))

def G (z : Euc d) := Real.exp (-(‖z‖^2)/2) / (Real.sqrt (2*Real.pi))^d
def lapG (z : Euc d) := (‖z‖^2 - (d:ℝ)) * G z
def phi (s : ℝ) := Real.exp (-(s^2)/2) / Real.sqrt (2*Real.pi)
def cdf (s : ℝ) := ∫ t in Set.Iic s, phi t

def grad (v : Euc d → ℝ) (x : Euc d) := (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ v x)
def perimeter (v : Euc d → ℝ) := ∫ x, ‖grad v x‖

structure Trial (v : Euc d → ℝ) : Prop where
  smooth : ContDiff ℝ 1 v
  range : ∀ x, 0 ≤ v x ∧ v x ≤ 1
  int : Integrable v
  grad_int : Integrable (grad v)

/-- The smooth approximation step before coarea in A2. -/
def Recovery (d : ℕ) : Prop :=
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    ∃ v : ℕ → Euc d → ℝ, (∀ i, Trial (v i)) ∧
      Limit (scale U) (fun i => ∫ x, |v i x - ind (U i) x|) 0 ∧
      Limit (scale U) (fun i => perimeter (v i)) 1

/-- Both radial tests of A2 for the original domains. -/
def Radial (d : ℕ) : Prop :=
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    Limit (scale U) (fun i => ∫ z, G z * shiftGap (U i) z) (2 * phi 0) ∧
    Limit (scale U) (fun i => ∫ z, lapG z * shiftGap (U i) z) (2 * phi 0)

/-- Scalar projection of the centered standard Gaussian. -/
def Projections (d : ℕ) : Prop :=
  Integrable (G (d := d)) ∧ Integrable (lapG (d := d)) ∧
  (∫ z : Euc d, G z) = 1 ∧ (∫ z : Euc d, lapG z) = 0 ∧
  ∀ n : Euc d, ‖n‖ = 1 → ∀ f : ℝ → ℝ, Measurable f →
    Integrable (fun s => phi s * f s) →
    Integrable (fun z => G z * f ⟪z,n⟫) ∧
    (∫ z, G z * f ⟪z,n⟫) = ∫ s, phi s * f s

end Profile
end Drum
end
