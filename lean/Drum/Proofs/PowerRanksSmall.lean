-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksMiddle
public import Drum.Proofs.PowerRanksTwo

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

private theorem P_lower (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {p t : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : p * X U ≤ t * h d) : p ≤ predict U t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have he : p ≤ t / M U := by
    rw [le_div_iff₀ (M_pos hU)]
    refine le_of_mul_le_mul_right ?_ (h_pos d)
    unfold X at ht; linarith only [ht]
  exact (Real.self_le_rpow_of_le_one hp hp' ((div_le_one hd0).mpr hd')).trans
    (Real.rpow_le_rpow hp he (by positivity))

private theorem high_coef (hd : 4 ≤ d) :
    0.45 + coef d (d + 1) * 0.45 ^ 2 ≤ 1 := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hp : ((d : ℝ) + 1) ^ (2 / (d : ℝ)) ≤ (d + 5) / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ d + 1)
      (show 2 / (d : ℝ) ≤ 1 / 2 by rw [div_le_iff₀ hd0]; linarith)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((d : ℝ) - 3)]
  have he : coef d (d + 1) ≤ 81 / 32 := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    field_simp
    nlinarith [sq_nonneg ((d : ℝ) - 4)]
  linarith

private theorem high_rank (hc : HeatComparison) (iso : Cheeger) (hd : 4 ≤ d)
    (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n) (hn' : d < n) (hx : X U ≤ 5 / 2) :
    0.063 * X U < G U 1 := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn : (d : ℝ) + 1 ≤ n := by exact_mod_cast hn'
  have he : 5 / 3 ≤ ((d : ℝ) + 1) * h d := by
    unfold h; field_simp; linarith
  have hp : 2 / 3 ≤ predict U n := P_lower (by omega) hU (by norm_num) (by norm_num)
    (by linarith [mul_le_mul_of_nonneg_right hdn (h_pos d).le])
  have hr := rank_at hc iso (by omega) hU hn (by positivity) hdn (by norm_num) (high_coef hd)
  refine lt_of_lt_of_le ?_ hr
  nlinarith only [hx, mul_le_mul hp he (by norm_num) ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hp), hp,
    mul_le_mul_of_nonneg_left he ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hp)]

private theorem cube_rpow {a : ℝ} (ha : 0 ≤ a) : (a ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 2 := by
  rw [← Real.rpow_mul_natCast ha, show ((2 : ℝ) / 3) * (↑(3 : ℕ) : ℝ) = 2 by norm_num,
    Real.rpow_two]

private theorem three_rank (hc : HeatComparison) (iso : Cheeger)
    {U : Set (Euc 3)} (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n)
    (hn' : 5 ≤ n) (hx : X U ≤ 5 / 2) : 0.063 * X U < G U 1 := by
  have hh : h 3 = 2 / 5 := by norm_num [h]
  have he : (5 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (by norm_num)
    rw [cube_rpow (by norm_num)]; norm_num
  have hb : 0.358 + coef 3 5 * 0.358 ^ 2 ≤ 1 := by
    unfold coef; push_cast; linarith only [he]
  have hdn : (5 : ℝ) ≤ n := by exact_mod_cast hn'
  have hp : 0.8 ≤ predict U n := P_lower (by decide) hU (by norm_num) (by norm_num)
    (by rw [hh]; linarith)
  have hr := rank_at hc iso (by decide) hU hn (by norm_num) hdn (by norm_num) hb
  rw [hh] at hr
  linarith only [hx, hr, hp]

private theorem fourth_rank (hc : HeatComparison) (iso : Cheeger)
    {U : Set (Euc 3)} (hU : IsFiniteVolOpen U) (hn : Cut U 1 4) (hx : X U ≤ 5 / 2) :
    0.02 * (↑(4 : ℕ) : ℝ) < G U 1 := by
  have hh : h 3 = 2 / 5 := by norm_num [h]
  have he : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2.52 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (by norm_num)
    rw [cube_rpow (by norm_num)]; norm_num
  have hb : 0.382 + coef 3 (↑(4 : ℕ)) * 0.382 ^ 2 ≤ 1 := by
    unfold coef; push_cast; linarith only [he]
  have hp : 0.74 ≤ predict U 4 := by
    have h4 : 16 / 25 ≤ 4 / M U := by
      rw [le_div_iff₀ (M_pos hU)]
      rw [X, hh] at hx
      linarith
    change 0.74 ≤ (4 / M U) ^ (2 / (↑(3 : ℕ) : ℝ))
    push_cast
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 2 / 3))
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (by positivity)
    rw [cube_rpow (by norm_num)]; norm_num
  have hr := rank_bound hc iso (by decide) hU hn (by decide) (by norm_num) hb
  rw [hh] at hr
  push_cast at hr ⊢
  linarith only [hr, hp]

private theorem plane_high (hc : HeatComparison) (iso : Cheeger)
    {U : Set (Euc 2)} (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n)
    (hn' : 9 ≤ n) (hx : X U ≤ 9 / 2) : 0.063 * X U < G U 1 := by
  have hh : h 2 = 1 / 2 := by norm_num [h]
  have hb : 0.1745 + coef 2 9 * 0.1745 ^ 2 ≤ 1 := by norm_num [coef]
  have hdn : (9 : ℝ) ≤ n := by exact_mod_cast hn'
  have hp : 1 ≤ predict U n := P_lower (by decide) hU zero_le_one le_rfl
    (by rw [hh]; linarith)
  have hr := rank_at hc iso (by decide) hU hn (by norm_num) hdn (by norm_num) hb
  rw [hh] at hr
  linarith only [hp, hr, hx]

private theorem plane_low (ht : PlaneGain)
    {U : Set (Euc 2)} (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n)
    (hn' : 3 ≤ n) (hn'' : n ≤ 8) : 0.02 * n < G U 1 := by
  have hm := M_pos hU
  have he := ht hU n hn' hn''
  have hl (m : ℕ) :
      M U * (∑ j ∈ Finset.range n, dirichletEig0 U j) +
        M U * ((m : ℝ) - n) - m * (m + 1 : ℝ) / 2 ≤ M U * G U 1 := by
    have hs := P_sum (by decide) hU m
    rw [show predict U m = m / M U by norm_num [predict, M],
      show h 2 = 1 / 2 by norm_num [h]] at hs
    field_simp at hs
    have hp := disc_partial (by decide) hU 1 zero_lt_one m
    have hx : (∑ j ∈ Finset.range m, (1 - predict U ((j : ℝ) + 1))) ≤ discrete U 1 1 :=
      (Finset.sum_le_sum (fun i _ => by rw [Real.rpow_one]; exact le_max_left _ _)).trans hp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hx
    rw [G, hn.sum_one hU]
    linarith only [hs, mul_le_mul_of_nonneg_left hx hm.le]
  apply lt_of_mul_lt_mul_left _ hm.le
  rcases le_total (M U) ((n : ℝ) + 1) with hu | hu
  · linarith only [hl n, he, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)]
  have hnl := hl (n + 1)
  rw [Nat.cast_succ] at hnl
  have hu' : (n : ℝ) ≤ 8 := by exact_mod_cast hn''
  linarith only [hnl, he, mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 - 0.02 * n by linarith)]

/-- All small and intermediate ranks. -/
theorem small_ranges_gain (hc : HeatComparison) (iso : Cheeger) (hb : Blanchi)
    (ht : PlaneGain) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {n : ℕ} (hn : Cut U 1 n) (hn' : d < n) (hx : X U ≤ 6)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) : 0 < G U σ := by
  have h1 : 0.02 * n < G U 1 → 0 < G U σ := fun he =>
    (sub_pos.mpr he).trans_le (power_first hd hU hn hs hs')
  have h2 := strict_of_second hb hd hU hs hs'
  rcases le_total (9 / 2) (X U) with hl | hl
  · exact h2 (middle_range hc iso hd hU hl hx)
  rcases hd.eq_or_lt with he | he
  · subst d
    by_cases ht' : 9 ≤ n
    · exact h2 (plane_high hc iso hU hn ht' hl)
    exact h1 (plane_low ht hU hn (by omega) (by omega))
  rcases le_total (5 / 2) (X U) with hm | hm
  · exact h2 (middle_three hc iso (by omega) hU hm hl)
  by_cases hd' : 4 ≤ d
  · exact h2 (high_rank hc iso hd' hU hn hn' hm)
  obtain rfl : d = 3 := by omega
  by_cases hn4 : 5 ≤ n
  · exact h2 (three_rank hc iso hU hn hn4 hm)
  obtain rfl : n = 4 := by omega
  exact h1 (fourth_rank hc iso hU hn hm)

theorem small_ranges (hc : HeatComparison) (iso : Cheeger) (hb : Blanchi)
    (ht : PlaneTable) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {n : ℕ} (hn : Cut U 1 n) (hn' : d < n) (hx : X U ≤ 6)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) : 0 < G U σ :=
  small_ranges_gain hc iso hb (planeGain_of_table ht) hd hU hn hn' hx hs hs'

end PowerRanks
end Drum
end
