-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Links
public import Drum.Proofs.SmallRanks
public import Drum.Proofs.Cheeger
public import Drum.Proofs.Blanchi
public import Drum.Proofs.HeatComplete
public import Drum.Proofs.HeatBall
public import Drum.Proofs.BridgeLaw
public import Drum.Proofs.Extension
public import Drum.Proofs.Mixture
public import Drum.Proofs.GaussianShift
public import Drum.Proofs.LineKernel
public import Drum.Proofs.IntervalGrid
public import Drum.Proofs.Axial
public import Drum.Proofs.CoreDensity
public import Drum.Proofs.SpeedFlow
public import Drum.Proofs.ChordAverage
public import Drum.Proofs.Transverse
public import Drum.Proofs.Sea
public import Drum.Proofs.Modulate
public import Drum.Proofs.Projection
public import Drum.Proofs.SmoothClip
public import Drum.Proofs.Fixed
public import Drum.Proofs.Moving
public import Drum.Proofs.Profile
public import Drum.Proofs.LocalRanks

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Paper

/-- Lemma 3.1. For a ≥ 1 and δ ≥ 0, the reciprocal of the multiplier minus one is at least (a +
2)δ²/12, with optimal coefficient for each a. -/
theorem lemma_3_1 : SharpMultiplier :=
  sharpMultiplier_proof

/-- Theorem 3.2. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and σ
≥ 1, the normalized deficit lies between the variational loss at the comparison time s = (d +
2σ)/(12 k²) and seven times that loss. At any r > 0, it is at most (1 + 6s/r) times the loss at
r. -/
theorem theorem_3_2 : HeatComparison :=
  heatComparison_proof lemma_3_1 projectionEstimate_proof upperTrial_proof

/-- Corollary 3.3. Let U be open with positive finite volume in dimension d ≥ 1. For t > 0 the
normalized trace loss lies between the loss at t/6 and seven times that quantity. -/
theorem corollary_3_3 : HeatTraceComparison :=
  heatTraceComparison_proof theorem_3_2

/-- Lemma 4.1. For d ≥ 2, open U of finite volume (possibly empty), unit vector e and E > 0,
the transverse translation estimate bounds the closed-count gap from below with a constant
depending only on d. -/
theorem lemma_4_1 : TranslationBound :=
  translationBound_proof countPhase_proof countLine_proof countChord_proof countMixtureInput_proof countGaussian_proof

/-- Lemma 5.1. For d ≥ 2, open U of positive finite volume and 0 < E ≤ 1, the signed count gap
satisfies the lower estimate with a dimension-dependent constant strictly below 58. -/
theorem lemma_5_1 : CountError :=
  countError_proof lemma_3_1 countPhase_proof countLine_proof countChord_proof countMixtureInput_proof countGaussian_proof
    (countAverage_of_projection projectionEstimate_proof)

/-- Theorem 6.1. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and
19/20 ≤ σ ≤ 1, the normalized deficit is at least one hundredth of the positive first-order
deficit. -/
theorem theorem_6_1 : BelowOne :=
  belowOne_proof capped_weight cap_integral intervalGrid_proof
    theorem_3_2 lemma_5_1

/-- Theorem 1.1. Let U be open with positive finite volume in dimension d ≥ 1. For every
positive frequency and real order at least 19/20, the Riesz mean is strictly below the
semiclassical volume term. -/
theorem theorem_1_1 : StrictBound :=
  strictBound_proof theorem_3_2 theorem_6_1

/-- Theorem 7.1. Let U be open with positive finite volume in dimension d ≥ 2. For k > 0 and σ
≥ 19/20, the discrete comparison holds at energy k². It is strict when k² exceeds the first
predicted energy. -/
theorem theorem_7_1 : DiscreteComparison :=
  discreteComparison_of_firstTwo theorem_3_2 lemma_5_1
    (cap_for_discrete theorem_3_2) cap_integral cheeger_proof blanchi_proof
    (PowerRanks.firstTwo_of_faberKrahn HeatCore.faber)

/-- Lemma 8.2. For b > 0, a real symmetric positive definite matrix R, and a continuous real
symmetric matrix potential on [0,b], a subspace of continuously differentiable paths witnesses
the trace lower bound on the strict negative index with free endpoints. -/
theorem lemma_8_2 : FreeEnds :=
  Neumann.freeEnds_of_flow Speed.flow

/-- Theorem 8.1. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 the
strict count at energy k² satisfies the lower bound with factor 32 multiplying the loss at the
first-order comparison time. -/
theorem theorem_8_1 : StrictCountBound :=
  strictCountBound_proof lemma_8_2 countFourier_proof countCoreDensity_proof

/-- Corollary 8.3. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and
σ ≥ 0 the signed normalized deficit is at least −616 times and at most 32 times the variational
loss at the comparison time. Order zero uses the inclusive count. -/
theorem corollary_8_3 : SignedBound :=
  signedBound_proof theorem_3_2 lemma_5_1 (signedAxialEstimate_proof lemma_8_2 countCoreDensity_proof) signedBetaIntegrals_proof
    (signedBound_interval_of_intervalCount intervalGrid_proof)

/-- Theorem 9.1. Let U be open with positive finite volume in dimension d ≥ 2. For real N ≥
2²⁴, disjoint blocks of consecutive ranks in [N,16N] contain at least N/3200 ranks in total.
Let η be the variational loss at time (d + 2)/(12 P(16N)) divided by 64 times the volume of U,
where P is the predicted energy. Then η ≥ N^(−1/d)/640 and each block contains at least Nη/2
ranks. At every rank j in these blocks the eigenvalue exceeds the prediction at j(1+η).
Throughout the closed interval between the predictions at j and j(1+η), every nonnegative order
has strict discrete comparison and a normalized deficit at least 1/17 of the positive
first-order deficit. -/
theorem theorem_9_1 : RankBlocks :=
  rankBlocks_proof theorem_3_2 theorem_8_1 theorem_7_1 cheeger_proof

/-- Proposition A5.1. For d ≥ 2 and δ > 0 there exist L > 1 and c > 0 such that the lower bound
holds at all σ > 0 for every open S of positive finite volume, open U ⊆ S and compact K ⊆ S ∖ U
satisfying TruncatedHalfSpace S K L δ. For all such S the upper bounds on removing any compact
K ⊆ S hold for 0 < σ < 1 and for σ ≥ 1, with a constant depending only on d and no half-space
restriction. -/
theorem proposition_A5_1 : Obstacle :=
  Barrier.obstacle_of_basis theorem_3_2 lemma_5_1 theorem_8_1 diagonalBounds HeatCore.smoothHeatBasis

/-- Theorem A1.2. Let d ≥ 2 and let the open sets have positive finite volume and Tᵢ(r)/Tᵢ(1) →
1 at every r > 0. For the three heat losses at any fixed positive time and the spectral deficit
at any fixed positive energy and positive order, the lower limit as i → ∞ of each normalized
quantity is at least its stated coefficient. Convergence to that coefficient at any one such
choice is equivalent to the crack condition holding for every 0 < τ < 1/2. For fixed t, E, σ >
0 and 0 < τ < 1/2, a single c > 0 depends only on these parameters and d. For each ε > 0 and
all sufficiently large i, each unnormalized excess is at least c times the crack cost minus
εTᵢ(1). The starting index may depend on ε and the sequence. Assumes the motion and bridge laws
at all positive times in each dimension at least two. -/
theorem theorem_A1_2
    (motion : ∀ d, 2 ≤ d → Moving.PointLaw d .content)
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : MovingBoundary :=
  movingBoundary_of_models corollary_3_3 corollary_8_3 proposition_A5_1
    (fun d hd => Moving.sharedKernelLaw (by omega)) (fun d hd U hu => Fixed.exists_resolves hu)
    (fun d h => Moving.brownian_from_points h (motion d h) (bridge d h))
    (fun d h => normalChartModels (normalCharts_proof d h))

/-- Theorem A1.1. For d ≥ 2 and a fixed open set of positive finite volume and finite
perimeter, take h ↓ 0. The lower limits of the three heat losses at h² divided by h, and of the
spectral deficit at h⁻² divided by h for every positive order, are at least the stated
multiples of the perimeter. For each such quantity, convergence to its bound is equivalent to
the capacity condition holding for every 0 < τ < 1/2. Assumes the motion and bridge laws at all
positive times in each dimension at least two. -/
theorem theorem_A1_1
    (motion : ∀ d, 2 ≤ d → Moving.PointLaw d .content)
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : FixedBoundary :=
  fixedBoundary_proof (theorem_A1_2 motion bridge)

/-- Theorem A7.1. For d ≥ 2, open sets of positive finite volume with Tᵢ(r)/Tᵢ(1) → 1 at every
r > 0, b > 1 and 0 < ε < 1/2, put Nᵢ equal to the order-zero Weyl constant times the volume of
Uᵢ. For all large i the interval [Nᵢ,bNᵢ] contains disjoint blocks of consecutive ranks, at
least ε(b − 1)Nᵢ/4096 ranks in total and at least εNᵢqᵢ(bNᵢ)/16 per block. Here qᵢ is the
relative boundary correction defined by correctionRatio. The eigenvalue at each such rank j
exceeds the prediction at j(1 + (1 − ε)qᵢ(j)). Between the original and shifted predictions,
endpoints included, the strict discrete comparison holds for every nonnegative order, with the
ε/8 lower bound for orders from zero through one. Assumes the bridge law at all positive times
in each dimension at least two. -/
theorem theorem_A7_1
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : MovingRanks :=
  movingRanks_proof theorem_7_1 corollary_8_3 theorem_3_2
    (Moving.window_of_bridge corollary_3_3 corollary_8_3 bridge)

/-- Corollary A7.2. For d ≥ 2 and a fixed open set of positive finite volume and finite
perimeter, b > 1 and 0 < ε < 1/2, at least ε(b − 1)N/8192 ranks in [N,bN] eventually satisfy
the strict inequality with the rank shifted by (1 − ε) times the perimeter correction for real
N tending to infinity. Assumes the bridge law at all positive times in each dimension at least
two. -/
theorem corollary_A7_2
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : FixedRanks :=
  fixedRanks_proof (theorem_A7_1 bridge)
    (by intro d hd U hu hv; exact Fixed.translation_limit (by omega) hu hv)
    (by intro d hd U hu hv; exact Fixed.perimeter_pos (by omega) hu hv)

end Paper

end Drum
end
