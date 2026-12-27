-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.TruncatedBound
public import Drum.Proofs.Threshold
public import Drum.Proofs.SharedHeat

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical



def heatDiagonal (d : ℕ) (U : Set (Euc d)) (t : ℝ) (x : Euc d) :=
  HeatDomain.kernel U t x x

theorem diagonalBounds : Barrier.DiagonalBounds heatDiagonal := by
  intro d hd S hS t ht
  constructor
  · intro x
    have h := HeatDomain.kernel_le_peak S ht x x
    rw [neg_div] at h
    exact h
  · intro K L δ hL hδ hs x hx
    exact truncated_diagonal (by omega) hS.1 ht hδ hL hs hx

theorem sharedFrames (hf : Barrier.FrameInput heatDiagonal) : ProjectionFrames :=
  Barrier.projectionFrames_of_bounds diagonalBounds hf

end Drum
end
