-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksVolume
public import Drum.Proofs.PowerRanksTrap

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

/-- The prediction inverts the continuous count, including rank zero. -/
theorem P_inv (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {t : ℝ} (ht : 0 ≤ t) :
    predict U t ^ ((d : ℝ) / 2) = t / M U := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  change ((t / M U) ^ (2 / (d : ℝ))) ^ ((d : ℝ) / 2) = _
  rw [← Real.rpow_mul (div_nonneg ht (M_pos hU).le),
    show 2 / (d : ℝ) * (d / 2) = 1 by field_simp, Real.rpow_one]

theorem cutoff_heat (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hB : b + coef d t * b ^ 2 ≤ 1) :
    riesz U 1 (predict U t) ≤ t * predict U t * h d * (1 - b) := by
  have hp := P_pos hU ht
  have hf := (hc (by omega : 1 ≤ d) hU (Real.sqrt_pos.mpr hp) (le_refl 1)).1
  rw [← deficit_sqrt U 1 hp, timeScale, Real.sq_sqrt hp.le, mul_one] at hf
  have hl := (volume_predict_bound iso hd hU ht hb hB).trans hf
  unfold deficit at hl
  have hw := weylConst_pos zero_le_one d
  have hm := M_pos hU
  have he := (div_le_iff₀ (show 0 < weylConst 1 d * predict U t ^ ((d : ℝ) / 2 + 1) by positivity)).mp
    (le_sub_comm.mp hl)
  refine he.trans_eq ?_
  rw [Real.rpow_add_one hp.ne', P_inv hd hU ht.le, weyl_one]
  unfold M at hm ⊢
  have hv := hU.vol_pos
  have hw' := weylConst_pos le_rfl d
  field_simp

theorem rank_linear (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n) :
    (∑ j ∈ Finset.range n, dirichletEig0 U j) -
    (∑ j ∈ Finset.range n, predict U ((j : ℝ) + 1)) ≤ G U 1 := by
  have hp := disc_partial hd hU 1 zero_lt_one n
  have hl : (∑ j ∈ Finset.range n, (1 - predict U ((j : ℝ) + 1))) ≤ discrete U 1 1 :=
    (Finset.sum_le_sum (fun i _ => by rw [Real.rpow_one]; exact le_max_left _ _)).trans hp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hl
  rw [G, hn.sum_one hU]
  linarith only [hl]

/-- Inequality (ds:rank) with a quadratic certificate at the cutoff. -/
theorem rank_bound (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n) (hn' : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) (hB : b + coef d n * b ^ 2 ≤ 1) :
    predict U n * (n * h d * b - 1 / 2) ≤ G U 1 := by
  have he := (partial_le_riesz hd hU (predict U n) n).trans
    (cutoff_heat hc iso hd hU (by exact_mod_cast hn' : (0 : ℝ) < n) hb hB)
  refine le_trans ?_ (rank_linear hd hU hn)
  linarith only [he, P_sum hd hU n]

/-- Monotonicity of t B(t), in a form avoiding any square root. -/
theorem coef_mono (hd : 2 ≤ d) {u t b : ℝ} (hu : 0 < u) (ht : u ≤ t)
    (hb : 0 ≤ b) (hB : b + coef d u * b ^ 2 ≤ 1) :
    b * (u / t) + coef d t * (b * (u / t)) ^ 2 ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have ht' := hu.trans_le ht
  have h1 := (div_le_one ht').mpr ht
  refine le_trans (add_le_add (mul_le_of_le_one_right hb h1) ?_) hB
  rw [mul_pow, mul_left_comm, mul_comm (coef d u)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
  unfold coef
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := Real.rpow_le_rpow_of_exponent_ge (div_pos hu ht') h1
    (show 2 / (d : ℝ) ≤ 2 from (div_le_iff₀ hd0).mpr (by linarith))
  rw [Real.rpow_two] at hr
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
  rw [← Real.mul_rpow ht'.le (by positivity), mul_div_cancel₀ _ ht'.ne']

theorem rank_at (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) {n : ℕ} (hn : Cut U 1 n)
    {u b : ℝ} (hu : 0 < u) (ht : u ≤ n)
    (hb : 0 ≤ b) (hB : b + coef d u * b ^ 2 ≤ 1) :
    predict U n * (u * h d * b - 1 / 2) ≤ G U 1 := by
  have hn' := hu.trans_le ht
  have hr := rank_bound hc iso hd hU hn (by exact_mod_cast hn') (by positivity)
    (coef_mono hd hu ht hb hB)
  rw [show (n : ℝ) * h d * (b * (u / n)) = u * h d * b by field_simp] at hr
  exact hr

end PowerRanks
end Drum
end
