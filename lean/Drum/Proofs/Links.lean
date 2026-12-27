-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Cap
public import Drum.Proofs.Interval
public import Drum.Proofs.ObstacleLayers
public import Drum.Proofs.ObstacleCounts
public import Drum.Proofs.BetaLaw
public import Drum.Proofs.UpperCount
public import Drum.Proofs.PowerRanks
public import Drum.Proofs.Trace
public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Records
public import Drum.Proofs.Plane
public import Drum.Proofs.CutMoment

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


/-- The average used to bound the count is the unit-cutoff instance of the
projection estimate. In both expressions Fourier frequency is in cycles. -/
theorem countAverage_of_projection (hp : ProjectionEstimate) : CountAverageInput := by
  intro d hd U hU
  obtain ⟨u, _, _, hi, he, _⟩ := hp (by omega : 1 ≤ d) hU zero_lt_one le_rfl
  have heq : ceCost U u = radialCost U u (chordCost d 1 1) := by
    funext ξ
    have hp' : ceP U ξ = ∫ x in U, Complex.exp ((-2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) := by
      rw [ceP, Real.fourier_eq', ← integral_indicator hU.1.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U
      · simp [hx, real_inner_comm ξ x]
      · simp [hx]
    simp only [ceCost, radialCost, fourierResidual, chordCost, hp', mul_one, add_sub_cancel_right,
      div_one]
  exact ⟨u, heq.symm ▸ hi, by rw [heq]; exact he⟩

theorem cap_for_discrete (hh : HeatComparison) : PowerRanks.CappedGap := by
  intro d hd U hU σ z C hs hs' hz hz' hC hl
  exact general_cap capped_weight hh hd hU hs hs' hz hz' hC hl

/-- Half-space spectral density and projection errors for compact obstacles. -/
def ProjectionFrames : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ →
    ∃ L τ r : ℝ, 1 < L ∧ 0 < τ ∧ 0 < r ∧
    ∀ S U K : Set (Euc d), IsFiniteVolOpen S → IsOpen U → U ⊆ S →
      IsCompact K → K ⊆ S \ U → TruncatedHalfSpace S K L δ → ObstacleFrame S U K τ r

/-- The cutoff trial construction before the scalar count estimates. -/
def CutoffTrials : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ B : ℝ, 0 < B ∧ ObstacleTrials d B

theorem obstacle_of_trials (hh : HeatComparison) (hc : CountError) (hs : StrictCountBound)
    (hf : ProjectionFrames) (ht : CutoffTrials) : Obstacle := by
  apply obstacle_proof obstacleLayers_proof hf
  intro d hd
  obtain ⟨B, _, hB⟩ := ht d hd
  obtain ⟨C, hBC, hC, hcounts⟩ := obstacleCounts_proof hh hc hs d hd B
  refine ⟨C, hC, ?_, hcounts⟩
  intro S K hS hK hsub u hu ho t ht ht'
  obtain ⟨v, hi, hr, hn, hg, he⟩ := hB S K hS hK hsub u hu ho t ht ht'
  refine ⟨v, hi, hr, fun x => ⟨(hn x).1, (hn x).2.1, ?_⟩, hg, he⟩
  exact (hn x).2.2.trans (mul_le_mul_of_nonneg_right hBC ht.le)

end Drum
end
