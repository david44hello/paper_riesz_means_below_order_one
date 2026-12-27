-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialApply
public import Drum.Proofs.AxialAverage
public import Drum.Proofs.AxialMesh
public import Drum.Proofs.AxialSystem
public import Drum.Proofs.AxialFinite

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical

/-- Section 4, equation geo:weighted. -/
theorem countPhase_proof  : CountPhaseInput :=
  Axial.transfer (Axial.unit_trials Axial.Flow.finite_phase
    (Axial.fourier_sections Axial.spectral) Axial.mesh Axial.average)

end Drum
end
