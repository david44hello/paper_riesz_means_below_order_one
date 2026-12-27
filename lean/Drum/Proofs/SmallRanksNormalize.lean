-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksExhaust
public import Drum.Proofs.SmallRanksWatson
public import Drum.Proofs.AxialNormalize

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

/-- Normalization of the Weyl prediction after multiplying by R².
This is the identity used in [Sums], proof of Lemma 5.4. -/
theorem radius_sq_predict_eq (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {x : ℝ} (hx : 0 ≤ x) :
    volRadius U ^ 2 * predict U x =
      4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * x ^ (2 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hv := hU.vol_pos
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hw := weylConst_pos le_rfl d
  have hg : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 * Real.sqrt Real.pi) ^ d := by
    rw [← Real.rpow_natCast, show (d : ℝ) / 2 = 1 / 2 * (d : ℝ) by ring,
      Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    norm_num
  have hbase : vol U / unitBallVol d * (x / (weylConst 0 d * vol U)) =
      2 ^ d * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 * x := by
    rw [ball_formula (show 1 ≤ d by omega), weylConst, hπ, add_zero, Real.Gamma_one,
      add_comm (1 : ℝ), mul_pow]
    field_simp
  unfold volRadius predict
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show 1 / (d : ℝ) * 2 = 2 / (d : ℝ) by ring,
    ← Real.mul_rpow (by positivity) (by positivity), hbase, Real.mul_rpow (by positivity) hx,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_div_cancel₀ _ hd'.ne', Real.rpow_two, ← Real.rpow_natCast_mul hg.le,
    Nat.cast_ofNat, show 2 * (2 / (d : ℝ)) = 4 / (d : ℝ) by ring]
  norm_num

theorem firstFactor_predict (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (k : ℕ) :
    firstFactor d * predict U k =
    (k : ℝ) ^ (2 / (d : ℝ)) * firstThreshold d / volRadius U ^ 2 := by
  have hr := radius_pos hU
  rw [eq_div_iff (by positivity), mul_comm _ (volRadius U ^ 2), mul_left_comm,
    radius_sq_predict_eq hd hU (Nat.cast_nonneg _), firstThreshold]
  ring

/-- Blanchi, 2612.03994v2, Λ_k on p. 1. -/
def blanchiLambda (U : Set (Euc d)) (k : ℕ) : ℝ :=
  (2 * Real.pi) ^ 2 * ((k : ℝ) / (unitBallVol d * vol U)) ^ (2 / (d : ℝ))

theorem blanchiLambda_eq (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (k : ℕ) :
    blanchiLambda U k = predict U k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hv := hU.vol_pos
  have hw := weylConst_pos le_rfl d
  have hp : (2 * Real.pi) ^ 2 = ((2 * Real.pi) ^ d) ^ (2 / (d : ℝ)) := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ hd'.ne', Real.rpow_two]
  rw [blanchiLambda, Axial.weyl_ball hd, hp,
    ← Real.mul_rpow (by positivity) (by positivity), predict]
  congr 1
  field_simp

/-- Blanchi, Theorem 1 (pp. 1–2), using the paper's Λ and R_d. -/
def BlanchiTheoremOne : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ k : ℕ, 1 ≤ k → blanchiR d ^ (2 / (d : ℝ)) * blanchiLambda U k ≤ dirichletEig U k

/-- Optional weaker input, if only the bounded case is available. -/
def BlanchiBounded : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U →
    ∀ k : ℕ, 1 ≤ k → blanchiR d ^ (2 / (d : ℝ)) * blanchiLambda U k ≤ dirichletEig U k

theorem blanchiRanks_of_theoremOne (hb : BlanchiTheoremOne) : BlanchiRanks := by
  intro d hd U hU k hk
  rw [← blanchiLambda_eq hd hU]
  exact hb hd hU k hk

theorem blanchiRanks_of_bounded (hb : BlanchiBounded) : BlanchiRanks := by
  intro d hd U hU k hk
  apply eig_of_bounded (by omega) hU
  intro W hs hW
  have hω := weylConst_pos le_rfl d
  have hR : 0 < blanchiR d := lt_of_lt_of_le (by norm_num) (blanchiR_lower hd)
  have hv : vol W ≤ vol U := ENNReal.toReal_mono hU.2.2.ne (measure_mono hs)
  have hW' := hW.isFiniteVolOpen
  have hm : 0 < weylConst 0 d * vol W := M_pos hW'
  refine le_trans ?_ (hb hd hW k hk)
  rw [blanchiLambda_eq hd hW']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg (Nat.cast_nonneg _) (M_pos hU).le)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm (mul_le_mul_of_nonneg_left hv hω.le))
    (by positivity)) (by positivity)

end PowerRanks
end Drum
