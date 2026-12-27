-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksVolume

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

/-- Section 9, (br:z), for every real x ≥ 1. -/
theorem rank_volume (iso : Cheeger) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {x : ℝ} (hx : 1 ≤ x) :
    2 / 5 * x ^ (-(1 : ℝ) / d) ≤ loss U (((d : ℝ) + 2) / (12 * predict U x)) / vol U := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hx0 : 0 < x := by linarith
  rw [le_div_iff₀ hU.vol_pos]
  apply volume_predict_bound iso hd hU hx0 (by positivity)
  have hq : 3 * ((d : ℝ) + 2) / (d : ℝ) ^ 2 ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have he : x ^ (2 / (d : ℝ)) * (x ^ (-(1 : ℝ) / d)) ^ 2 = 1 := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0, Nat.cast_ofNat,
      show 2 / (d : ℝ) + -1 / d * 2 = 0 by ring, Real.rpow_zero]
  have hv : x ^ (-(1 : ℝ) / d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd0.le)
  rw [coef, mul_pow, mul_mul_mul_comm (3 * ((d : ℝ) + 2) / (d : ℝ) ^ 2), he]
  linarith only [hq, hv]

/-- The lower bound for η in Theorem 9.1 already holds for N ≥ 1. -/
theorem eta_lower (iso : Cheeger) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {N : ℝ} (hN : 1 ≤ N) : N ^ (-(1 : ℝ) / d) / 640 ≤ eta U N := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hn : 0 < N := by linarith
  have hf : 1 / 4 ≤ (16 : ℝ) ^ (-(1 : ℝ) / d) := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
      (show 1 / (d : ℝ) ≤ 1 / 2 by rw [div_le_iff₀ hd0]; linarith)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    norm_num
  have he := rank_volume iso hd hU (show 1 ≤ 16 * N by linarith)
  rw [Real.mul_rpow (by norm_num) hn.le] at he
  rw [eta, mul_comm (64 : ℝ), ← div_div]
  linarith only [he, mul_le_mul_of_nonneg_right hf
    (Real.rpow_nonneg hn.le (-(1 : ℝ) / d))]

end PowerRanks
end Drum
end
