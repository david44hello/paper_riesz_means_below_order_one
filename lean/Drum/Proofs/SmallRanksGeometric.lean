-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksBall
public import Drum.Proofs.SmallRanksNormalize

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-! ## A second route using geometric statements alone

The comparison domains are one ball of the given volume for rank one
and a ball of half the volume for rank two. In the latter case λ₁ of
either component equals λ₂ of the two-ball minimizer. -/

/-- A centered ball with half of the volume of U. -/
def halfVolBall {d : ℕ} (U : Set (Euc d)) :=
  Metric.ball (0 : Euc d) ((vol U / 2 / unitBallVol d) ^ (1 / (d : ℝ)))

/-- Classical Faber–Krahn in geometric form on bounded open sets. -/
def FaberKrahnBalls : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U →
    dirichletEig (equalVolBall U) 1 ≤ dirichletEig U 1

/-- Classical Krahn–Szegő in geometric form on bounded open sets. -/
def KrahnSzegoBalls : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U →
    dirichletEig (halfVolBall U) 1 ≤ dirichletEig U 2

open BallEstimate
variable {d : ℕ} {U : Set (Euc d)}

/-- A spectral definition of the first zero, avoiding the need for a
formal theory of Bessel functions or any assertion about their zeros. -/
def ballRoot (d : ℕ) := Real.sqrt (dirichletEig (unit d) 1)

theorem ballRoot_sq (d : ℕ) : ballRoot d ^ 2 = dirichletEig (unit d) 1 :=
  Real.sq_sqrt (dirichletEig0_nonneg _ _)

theorem ballRoot_lower : BesselLower ballRoot := by
  intro d hd
  rw [ballRoot_sq]
  exact (unit_strict hd).le

theorem eig_ball_eq {r : ℝ} (hr : 0 < r) :
    dirichletEig (Metric.ball (0 : Euc d) r) 1 = ballRoot d ^ 2 / r ^ 2 := by
  have he : Metric.ball (0 : Euc d) r = dilateSet r (unit d) := by
    ext x
    simp [BallEstimate.unit, dilateSet, Metric.mem_ball, norm_smul, abs_of_pos hr,
      inv_mul_lt_iff₀ hr]
  rw [ballRoot_sq, he, dirichletEig, dirichletEig, dirichletEig0_dilateSet hr, zpow_neg,
    zpow_two, ← sq, div_eq_inv_mul]

theorem eig_halfVolBall (hU : IsFiniteVolOpen U) :
    dirichletEig (halfVolBall U) 1 =
      (2 : ℝ) ^ (2 / (d : ℝ)) * ballRoot d ^ 2 / volRadius U ^ 2 := by
  have hv := hU.vol_pos
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  rw [halfVolBall, eig_ball_eq (by positivity),
    show vol U / 2 / unitBallVol d = vol U / unitBallVol d / 2 by ring,
    Real.div_rpow (by positivity) (by positivity), div_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
    show 1 / (d : ℝ) * 2 = 2 / (d : ℝ) by ring, div_div_eq_mul_div, mul_comm]
  rfl

theorem faberKrahn_of_balls (hf : FaberKrahnBalls) : FaberKrahnBounded ballRoot := by
  intro d hd U hU
  rw [← eig_ball_eq (radius_pos hU.isFiniteVolOpen)]
  exact hf hd hU

theorem krahnSzego_of_balls (hs : KrahnSzegoBalls) : KrahnSzegoBounded ballRoot := by
  intro d hd U hU
  rw [← eig_halfVolBall hU.isFiniteVolOpen]
  exact hs hd hU

end PowerRanks
end Drum
