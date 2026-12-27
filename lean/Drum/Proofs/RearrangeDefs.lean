-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Rearrange
variable {d : ℕ}

def integralPair (g : Euc d → ℝ) (w : ℝ → ℝ) :=
  ∫ x, g x * ∫ y, g y * w (dist x y)

def moment (g : Euc d → ℝ) := ∫ x, ‖x‖ * g x

structure Candidate (f : Euc d → ℝ) (L : ℝ≥0) (R M : ℝ) (g : Euc d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  lip : LipschitzWith L g
  off : ∀ x, R ≤ ‖x‖ → g x = 0
  support : vol (Function.support g) ≤ M
  equal : mass g = mass f
  major : ∀ w : ℝ → ℝ, Continuous w → AntitoneOn w (Ici 0) →
    integralPair f w ≤ integralPair g w

def Polarization (d : ℕ) : Prop :=
  ∀ (f : Euc d → ℝ) (L : ℝ≥0) (R M : ℝ) (g : Euc d → ℝ), Candidate f L R M g →
  ∀ x y, ‖x‖ < ‖y‖ → g x < g y →
    ∃ h, Candidate f L R M h ∧ moment h < moment g

def BallComparison (d : ℕ) : Prop :=
  ∀ {U : Set (Euc d)}, IsBoundedPosOpen U → ∀ f ∈ testFunctions U,
    ∃ g : Euc d → ℝ, Continuous g ∧ HasCompactSupport g ∧
      tsupport g ⊆ equalVolBall U ∧ mass g = mass f ∧
      ∀ w : ℝ → ℝ, Continuous w → AntitoneOn w (Ici 0) → (∀ r, 0 ≤ r → 0 ≤ w r) →
        integralPair f w ≤ integralPair g w

end Rearrange

end Drum
end
