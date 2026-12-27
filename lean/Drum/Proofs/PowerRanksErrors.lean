-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksTrap

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

private theorem xp_in (hU : IsFiniteVolOpen U) (i : ℕ) : xp U 1 i ≤ 1 := by
  exact max_le (sub_le_self _ (P_pos hU (by positivity)).le) zero_le_one

private theorem err_lo {σ a z : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) (ha : 0 < a) (hz : 0 ≤ z) :
    a ^ (1 - σ) * z ^ σ - z ≤ 0.0195 * a := by
  have hσ : 0 < σ := by linarith
  refine (power_errors σ a z hs hs' ha hz).1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hh : 1 - σ ≤ 0.0195 * (Real.exp 1 * σ) := by
    nlinarith only [hs, mul_le_mul Real.exp_one_gt_d9.le hs (by norm_num) (Real.exp_pos 1).le]
  linarith only [mul_le_mul_of_nonneg_right hh ha.le]

private theorem err_hi {σ a z : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) (ha : 0 < a) (hz : 0 ≤ z) :
    z - a ^ (1 - σ) * z ^ σ ≤ 0.0185 / a * z ^ 2 := by
  refine (power_errors σ a z hs hs' ha hz).2.trans ?_
  have hh : 1 - σ ≤ 0.0185 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg z)]

theorem y_error (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n)
    {σ a : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) (ha : 0 < a) :
    a ^ (1 - σ) * riesz U σ 1 - riesz U 1 1 ≤ n * (0.0195 * a) := by
  rw [hn.sum hU (by linarith : 0 < σ) le_rfl, hn.sum hU zero_lt_one le_rfl,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_one] using
    (Finset.sum_le_sum (s := Finset.range n) fun i _ =>
      err_lo hs hs' ha (show 0 ≤ yp U 1 i from le_max_right _ _))

theorem x_error (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {σ : ℝ}
    (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) :
    discrete U 1 1 - h d ^ (1 - σ) * discrete U σ 1 ≤ 0.037 * X U := by
  have hh := h_pos d
  have h2 := mul_le_mul_of_nonneg_left (disc_square hd hU)
    (show 0 ≤ 0.0185 / h d by positivity)
  obtain ⟨m, -, hm⟩ := P_larger hd hU 1 0
  refine le_trans ?_ (h2.trans_eq (by field_simp; ring))
  rw [disc_sum hU zero_lt_one hm, disc_sum hU (by linarith : 0 < σ) hm,
    disc_sum hU (by norm_num : (0 : ℝ) < 2) hm, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [Real.rpow_one, Real.rpow_two]
  exact Finset.sum_le_sum fun i _ => err_hi hs hs' hh (le_max_right _ _)

theorem power_first (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) :
    G U 1 - 0.02 * n ≤ G U σ := by
  have hy := y_error hU hn hs hs' zero_lt_one
  rw [Real.one_rpow, one_mul] at hy
  obtain ⟨m, -, hm⟩ := P_larger hd hU 1 0
  have hx : discrete U 1 1 ≤ discrete U σ 1 := by
    rw [disc_sum hU zero_lt_one hm, disc_sum hU (by linarith : 0 < σ) hm]
    simp only [Real.rpow_one]
    exact Finset.sum_le_sum fun i _ => Real.self_le_rpow_of_le_one (le_max_right _ _) (xp_in hU i) hs'
  unfold G
  linarith only [hy, hx, Nat.cast_nonneg (α := ℝ) n]

theorem power_second (hb : Blanchi) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) :
    G U 1 - 0.063 * X U ≤ h d ^ (1 - σ) * G U σ := by
  obtain ⟨n, hn⟩ := cut_exists hd hU 1
  have hm := hb hd hU zero_lt_one
  rw [Real.one_rpow, mul_one] at hm
  have hn' : (n : ℝ) ≤ 25 / 19 * M U := (Nat.cast_le.mpr (hn.count hd hU)).trans hm
  have hx := x_error hd hU hs hs'
  have hy := (y_error hU hn hs hs' (h_pos d)).trans (mul_le_mul_of_nonneg_right hn'
    (show 0 ≤ 0.0195 * h d from mul_nonneg (by norm_num) (h_pos d).le))
  have hp := X_pos hU
  unfold G
  unfold X at hx hp ⊢
  linarith only [hx, hy, hp]

theorem strict_of_second (hb : Blanchi) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) (hg : 0.063 * X U < G U 1) :
    0 < G U σ :=
  pos_of_mul_pos_right ((sub_pos.mpr hg).trans_le (power_second hb hd hU hs hs'))
    (Real.rpow_nonneg (h_pos d).le _)

end PowerRanks
end Drum
end
