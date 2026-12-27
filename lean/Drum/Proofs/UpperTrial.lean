-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialReal
public import Drum.Proofs.Plane
public import Drum.Proofs.Multiplier
public import Drum.Proofs.Projection
public import Drum.Proofs.Modulate
public import Drum.Proofs.Sea
public import Drum.Proofs.CutMoment
public import Drum.Proofs.SmoothClip

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-- Real Dirichlet spectral expansion on the smooth core. -/
theorem dirichletExpansion_proof : Trial.DirichletExpansion := by
  intro d hd U hU
  obtain ⟨_, φ, hm⟩ := UpperTrial.makeRealModes hd hU
  exact ⟨φ, hm.expansion hd hU⟩

/-- Upper comparison in Theorem 3.2. -/
theorem upperTrial_proof : ClippedRayleigh :=
  clippedRayleigh_proof dirichletExpansion_proof modulation_proof
    clipApproximation_proof seaIdentities_proof cutFirstMoment_proof

/-- Theorem 3.2, combining the two unconditional comparisons. -/
theorem upperTrial_heatComparison_proof : HeatComparison :=
  heatComparison_proof sharpMultiplier_proof projectionEstimate_proof upperTrial_proof


end Drum
end
