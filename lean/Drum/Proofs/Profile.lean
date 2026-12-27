-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileAssemble
public import Drum.Proofs.ProfileRecovery
public import Drum.Proofs.ProfileRadial
public import Drum.Proofs.ProfileProjections

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-- Section A2. The signed chart and its normal distribution work for
every fixed Gaussian displacement and all continuous level tests. -/
theorem normalCharts_proof :
    ∀ d, 2 ≤ d → ∃ F : Moving.Charts d, Moving.FixedShift F ∧ Moving.Levels F :=
  fun _ hd => Profile.charts_of_estimates hd (Profile.recovery_proof hd)
    (Profile.radial_proof hd) (Profile.projections_proof hd)

end Drum
end
