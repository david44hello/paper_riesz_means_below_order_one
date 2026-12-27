-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseAxial
public import Drum.Proofs.TransverseBand

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical


/-- Real finite Fourier families with a prescribed axial direction.
The proof uses paired modes and positive quadrature on an interior ball. -/
theorem transverseFourier_proof : TransverseFourierInput :=
  Transverse.fourier_of_bands Transverse.bands

/-- The approximation input to Theorem 8.1. -/
theorem countFourier_proof : CountFourierInput :=
  countFourier_of_transverse transverseFourier_proof

/-- The estimate used in Corollary 8.3, with the Fourier input discharged. -/
theorem signedAxialEstimate_proof (h : FreeEnds) (core : CountCoreDensity) : SignedAxialEstimate :=
  signedAxial_of_fourier h transverseFourier_proof core

end Drum
end
