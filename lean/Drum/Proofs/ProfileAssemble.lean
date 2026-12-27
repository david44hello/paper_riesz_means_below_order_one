-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileLevelLaw

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-- The deterministic A2 conclusion on the common chart family,
factored through the three independent estimates in ProfileDefs. -/
theorem charts_of_estimates (hd : 2 ≤ d) (hrec : Recovery d) (hrad : Radial d)
    (hproj : Projections d) :
    ∃ F : Moving.Charts d, Moving.FixedShift F ∧ Moving.Levels F := by
  have hd' : 1 ≤ d := by omega
  exact ⟨charts hd', shift_proof hd' hproj hrad hrec, levels_proof hd' hproj hrad hrec⟩

end Profile
end Drum
end
