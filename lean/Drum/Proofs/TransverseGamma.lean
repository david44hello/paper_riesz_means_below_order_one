-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseBase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem weyl_pos {a : ℝ} (ha : -1 < a) (n : ℕ) : 0 < weylConst a n := by
  have : 0 < 1 + a := by linarith
  unfold weylConst
  positivity

theorem half_weyl (n : ℕ) :
    weylConst (1/2) n = π * weylConst 0 (n+1) := by
  unfold weylConst
  rw [add_zero, Real.Gamma_one, Nat.cast_succ, show 1 + 1/2 + (n : ℝ)/2 =
    1 + (n + 1)/2 by ring, show (1 : ℝ) + 1/2 = 1/2 + 1 by ring,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show ((n : ℝ) + 1) / 2 = n / 2 + 1 / 2 by ring,
    Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  rw [show √(4 : ℝ) = 2 by norm_num]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem neg_half_weyl (n : ℕ) :
    weylConst (-1/2) n = ((n : ℝ) + 1) * weylConst (1/2) n := by
  unfold weylConst
  rw [show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num,
    show 1 + 1/2 + (n : ℝ)/2 = (1/2 + n/2) + 1 by ring,
    Real.Gamma_add_one (by positivity : 1/2 + (n : ℝ)/2 ≠ 0),
    show (1 : ℝ) + 1/2 = 1/2 + 1 by ring,
    Real.Gamma_add_one (by norm_num)]
  field_simp
  ring

private theorem gamma_quarters :
    Gamma (1/4) * Gamma (3/4) = √2 * (Gamma (1/2)) ^ 2 := by
  rw [show (3 : ℝ)/4 = 1 - 1/4 by norm_num, Real.Gamma_mul_Gamma_one_sub,
    show π * (1/4) = π/4 by ring, Real.sin_pi_div_four, Real.Gamma_one_half_eq,
    Real.sq_sqrt Real.pi_pos.le]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem gamma_midpoint (x : ℝ) (hx : 0 ≤ x) :
    Gamma (1/2 + x) ^ 2 ≤ Gamma (1/4 + x) * Gamma (3/4 + x) := by
  have h := Real.convexOn_log_Gamma.2 (show 1/4 + x ∈ Ioi (0 : ℝ) from by simp; positivity)
    (show 3/4 + x ∈ Ioi (0 : ℝ) from by simp; positivity)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, Function.comp_apply] at h
  rw [show 1/2 * (1/4+x) + 1/2 * (3/4+x) = 1/2 + x by ring] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity)]
  push_cast; linarith

theorem weyl_product (n : ℕ) :
    weylConst (-3/4) n * weylConst (-1/4) n ≤ √2 * (weylConst (-1/2) n) ^ 2 := by
  have h := gamma_midpoint ((n : ℝ) / 2) (by positivity)
  unfold weylConst
  rw [show (1 : ℝ) + -3/4 = 1/4 by norm_num, show (1 : ℝ) + -1/4 = 3/4 by norm_num,
    show (1 : ℝ) + -1/2 = 1/2 by norm_num, div_mul_div_comm, gamma_quarters, div_pow]
  field_simp
  rw [show (1 + (n : ℝ)) / 2 = 1/2 + n/2 by ring,
    show (2 + 4 * (n : ℝ)) / (2 * 4) = 1/4 + n/2 by ring,
    show (2 * 3 + 4 * (n : ℝ)) / (2 * 4) = 3/4 + n/2 by ring]
  exact h

theorem moment_bound (n : ℕ) :
    √π / (2 * √2) * √(weylConst (-3/4) n * weylConst (-1/4) n) ≤
      √(√(π ^ 2 / 32)) * weylConst (-1/2) n := by
  have h0 := weyl_pos (by norm_num : (-1 : ℝ) < -3/4) n
  have h1 := weyl_pos (by norm_num : (-1 : ℝ) < -1/4) n
  have h2 := weyl_pos (by norm_num : (-1 : ℝ) < -1/2) n
  have he : √(π ^ 2 / 32) = π / 8 * √2 := by
    rw [← Real.sqrt_sq (show 0 ≤ π / 8 * √2 by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    congr 1; ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ weylConst (-3/4) n * weylConst (-1/4) n),
    Real.sq_sqrt (by positivity), he, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left (weyl_product n) Real.pi_pos.le]

end Transverse
end Drum
end
