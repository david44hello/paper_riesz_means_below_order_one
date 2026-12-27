-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksWatson

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-! ## A direct lower bound on the unit ball

Set s = ‖x‖² and ν = d/2. Completing the square with the radial field
X(x) = a(s)x gives div X − ‖X‖² = 2νa + s(2a' − a²).
Choose a(s) = 2/(1−s) + ν − b(1−s), with b = ν²/(2ν+6).
The singular terms cancel and the minimum is attained at the center.
This yields both comparisons needed in the numerical argument without
any information on Bessel zeros. -/

namespace BallEstimate

def b (ν : ℝ) := ν ^ 2 / (2 * ν + 6)
def a (ν s : ℝ) := 2 / (1 - s) + (ν - b ν * (1 - s))
def slope (ν s : ℝ) := 2 / (1 - s) ^ 2 + b ν
def lower (ν : ℝ) := 4 * ν + 2 * ν * (ν - b ν)

theorem deriv_a (ν : ℝ) {s : ℝ} (hs : s < 1) : HasDerivAt (a ν) (slope ν s) s := by
  have ht := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
  have h := ((hasDerivAt_const s (2 : ℝ)).div ht (sub_ne_zero.mpr hs.ne')).add
    ((hasDerivAt_const s ν).sub (ht.const_mul (b ν)))
  convert h using 1
  · rfl
  simp only [slope, Pi.sub_apply]
  ring

theorem b_le {ν : ℝ} (hν : 0 ≤ ν) : 2 * b ν ≤ ν := by
  rw [b, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem radial_bound {ν s : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (hs' : s < 1) :
    lower ν ≤ 2 * ν * a ν s + s * (2 * slope ν s - a ν s ^ 2) := by
  have hb : 0 ≤ b ν := by unfold b; positivity
  have hc : 0 ≤ ν - b ν * (1 - s) := by nlinarith [b_le hν]
  have hu : ν - b ν * (1 - s) ≤ ν :=
    sub_le_self _ (mul_nonneg hb (sub_nonneg.mpr hs'.le))
  have he : 2 * ν * a ν s + s * (2 * slope ν s - a ν s ^ 2) =
      lower ν + s * (ν ^ 2 - (ν - b ν * (1 - s)) ^ 2) := by
    have h1 : 0 < 1 - s := by linarith
    unfold a slope lower b
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr (pow_le_pow_left₀ hc hu 2)))

theorem lower_large {ν : ℝ} (hν : 0 < ν) : (ν - 1) * (ν + 1) < lower ν := by
  have ht := mul_le_mul_of_nonneg_left (b_le hν.le) hν.le
  unfold lower
  linarith

theorem lower_small {ν : ℝ} (hν : 0 < ν) : 4 * ν * Real.sqrt (ν + 1) < lower ν := by
  have hp : 0 ≤ lower ν := by
    unfold lower
    have : 0 ≤ ν - b ν := by linarith [b_le hν.le]
    positivity
  refine lt_of_pow_lt_pow_left₀ 2 hp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have he : lower ν ^ 2 - (4 * ν) ^ 2 * (ν + 1) =
      ν ^ 4 * (ν ^ 2 + 4 * ν + 12) / (ν + 3) ^ 2 := by
    unfold lower b
    field_simp
    ring
  rw [← sub_pos, he]
  positivity

theorem threshold_lt {d : ℕ} (hd : 2 ≤ d) : firstThreshold d < lower ((d : ℝ) / 2) := by
  have hv : 0 < (d : ℝ) / 2 := by positivity
  rcases hd.eq_or_lt with rfl | hd'
  · rw [firstThreshold_plane]
    have h := lower_small hv
    norm_num at h ⊢
    exact h
  rw [firstThreshold_higher hd']
  by_cases h : 24 ≤ d
  · exact (stirling_gamma_upper_d24 d h).trans_lt (lower_large hv)
  · exact (G_nu_le_watson d hd (by omega)).trans_lt (lower_small hv)

end BallEstimate

end PowerRanks
end Drum
