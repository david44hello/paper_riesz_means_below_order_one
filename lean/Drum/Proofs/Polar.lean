-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RearrangeDefs
public import Drum.Proofs.PolarKernel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Rearrange
variable {d : ℕ}

/-- A single polarization across the perpendicular bisector moves the larger
value toward the origin. The argument works in every dimension. -/
theorem polarization (hd : 2 ≤ d) : Polarization d := by
  clear hd
  intro f L R M g hg x y hxy hwrong
  obtain ⟨S, hS⟩ := Polar.bisector hxy
  have hL := S.sort_lip g hg.lip
  have hoff := S.sort_off g hg.nonneg hg.off
  have h₀ : Polar.OnBall R g := ⟨hg.lip.continuous, hg.off⟩
  have h₁ : Polar.OnBall R (S.sort g) := ⟨hL.continuous, hoff⟩
  refine ⟨S.sort g, ⟨S.sort_nonneg g hg.nonneg, hL, hoff, ?_, ?_, ?_⟩, ?_⟩
  · rw [S.sort_vol h₀ h₁]
    exact hg.support
  · exact (S.sort_mass h₀ h₁).trans hg.equal
  · intro w hw ha
    exact (hg.major w hw ha).trans (S.sort_integralPair h₀ h₁ hw ha)
  · exact S.sort_moment h₀ h₁ (p := x) (by rwa [hS]) (by rwa [hS])


end Rearrange
end Drum
end
