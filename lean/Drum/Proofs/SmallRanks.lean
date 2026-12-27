-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksNormalize
public import Drum.Proofs.SmallRanksGeometric
public import Drum.Proofs.SmallRanksKrahn

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-- From the bounded geometric inequalities and the numerical part of
[Sums], proof of Lemma 5.4, to the two bounds used in the discrete comparison. -/
theorem firstTwo_of_bessel {j : ℕ → ℝ}
    (hf : FaberKrahnBounded j) (hs : KrahnSzegoBounded j) (hj : BesselLower j) :
    FirstTwo := by
  intro d hd U hU k hk hk'
  change firstFactor d * predict U k ≤ _
  rw [firstFactor_predict hd hU]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hj hd) (by positivity : 0 ≤ (k : ℝ) ^ (2 / (d : ℝ))))
    (sq_nonneg _)).trans ?_
  interval_cases k
  · rw [Nat.cast_one, Real.one_rpow, one_mul]
    exact faberKrahn_of_bounded hf hd hU
  · rw [Nat.cast_ofNat]
    exact krahnSzego_of_bounded hs hd hU

/-- Only the two bounded inequalities and the two classical Watson inputs
are external. All dimension-dependent comparisons are checked in Lean. -/
theorem firstTwo_of_watson {j : ℕ → ℝ}
    (hf : FaberKrahnBounded j) (hs : KrahnSzegoBounded j)
    (hw : WatsonSum j) (hl : WatsonLarge j) : FirstTwo :=
  firstTwo_of_bessel hf hs (besselLower_of_watson hw hl)

/-- Alternative with only the bounded geometric inequalities as inputs.
The ball lower bound follows directly from a radial vector field. -/
theorem firstTwo_of_balls (hf : FaberKrahnBalls) (hs : KrahnSzegoBalls) : FirstTwo :=
  firstTwo_of_bessel (faberKrahn_of_balls hf) (krahnSzego_of_balls hs) ballRoot_lower

/-- The only input is geometric Faber–Krahn on bounded open sets. -/
theorem firstTwo_of_faberKrahn (hf : FaberKrahnBalls) : FirstTwo :=
  firstTwo_of_balls hf (krahnSzegoBalls_of_faberKrahn hf)

end PowerRanks
end Drum
