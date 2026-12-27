-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksUnit

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

private theorem strict_prefix (hf : FirstRanks) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (h1 : ∀ E : ℝ, 0 < E → ComparisonAt U 1 E) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, (dirichletEig0 U i - predict U ((i : ℝ) + 1)) := by
  by_cases hn' : n = 1
  · subst n
    simpa using sub_pos.mpr (hf hd hU).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : predict U 1 < predict U n := Real.rpow_lt_rpow
    (div_nonneg zero_le_one (M_pos hU).le) ((div_lt_div_iff_of_pos_right (M_pos hU)).mpr ht)
    (by positivity)
  have he := (h1 (predict U n) (P_pos hU (by positivity))).2 hp
  have hsum : discrete U 1 (predict U n) = (n : ℝ) * predict U n -
      ∑ i ∈ Finset.range n, predict U ((i : ℝ) + 1) := by
    rw [disc_sum hU zero_lt_one (le_refl (predict U n)), ← nsmul_eq_mul, ← Finset.card_range n,
      ← Finset.sum_const, Finset.card_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    rw [Real.rpow_one, xp, max_eq_left (sub_nonneg.mpr (P_mono hU
      (show (0 : ℝ) ≤ i + 1 by positivity) (Nat.cast_nonneg n) hi'))]
  rw [hsum] at he
  rw [Finset.sum_sub_distrib]
  linarith only [he, partial_le_riesz hd hU (predict U n) n]

private theorem tangent {x y σ : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hs : 1 ≤ σ) :
    σ * y ^ (σ - 1) * (x - y) ≤ x ^ σ - y ^ σ := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x / y - 1 by linarith [div_nonneg hx hy.le]) hs
  rw [show 1 + (x / y - 1) = x / y by ring, Real.div_rpow hx hy.le,
    le_div_iff₀ (by positivity)] at h
  rw [Real.rpow_sub_one hy.ne']
  field_simp at h ⊢
  linarith only [h]

private theorem abel_strict (w g : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hw : 0 < w (n - 1)) (hm : Antitone w)
    (hg : ∀ m, 0 < m → 0 < ∑ i ∈ Finset.range m, g i) :
    0 < ∑ i ∈ Finset.range n, w i * g i := by
  have he := Finset.sum_range_by_parts w g n
  simp only [smul_eq_mul] at he
  rw [he]
  apply sub_pos.mpr
  refine lt_of_le_of_lt (Finset.sum_nonpos ?_) (mul_pos hw (hg n hn))
  intro i _
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm (Nat.le_succ _)))
    (hg (i + 1) (Nat.succ_pos _)).le

/-- Order-one comparison implies the comparison above one. At the cutoff
P_n it yields strict partial sum inequalities. Apply the tangent inequality
with the decreasing weights σ y_i^(σ-1) and sum by parts. -/
theorem higher_order (hf : FirstRanks) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (h1 : ∀ E : ℝ, 0 < E → ComparisonAt U 1 E) (E : ℝ) {σ : ℝ} (hs : 1 ≤ σ) :
    ComparisonAt U σ E := by
  have hs0 : 0 < σ := by linarith
  obtain ⟨n, hn⟩ := cut_exists hd hU E
  rcases Nat.eq_zero_or_pos n with hz | hp
  · exact first_cases hf hd hU hs0 hn (by omega)
  let w (i : ℕ) := σ * yp U E i ^ (σ - 1)
  let g (i : ℕ) := dirichletEig0 U i - predict U ((i : ℝ) + 1)
  have hm : Antitone w := by
    intro i j hij
    have he := dirichletEig0_mono (by omega) hU.1 (nonempty hU) hij
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (sub_le_sub_left he E) le_rfl) (sub_nonneg.mpr hs)) hs0.le
  have hy (i : ℕ) (hi : i < n) : 0 < yp U E i :=
    lt_max_of_lt_left (sub_pos.mpr ((hn i).mp hi))
  have hw : 0 < w (n-1) := mul_pos hs0 (Real.rpow_pos_of_pos (hy _ (by omega)) _)
  have hsum := abel_strict w g n hp hw hm fun _ hi => strict_prefix hf hd hU h1 hi
  have he : riesz U σ E < discrete U σ E := by
    rw [hn.sum hU hs0 le_rfl]
    refine lt_of_lt_of_le ?_ (disc_partial hd hU E hs0 n)
    rw [← sub_pos, ← Finset.sum_sub_distrib]
    refine hsum.trans_le (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have hlo : g i ≤ xp U E i - yp U E i := by
      rw [yp, max_eq_left (sub_nonneg.mpr ((hn i).mp hi').le)]
      unfold g xp
      linarith only [le_max_left (E - predict U ((i : ℝ) + 1)) (0 : ℝ)]
    exact (mul_le_mul_of_nonneg_left hlo (mul_nonneg hs0.le
      (Real.rpow_nonneg (hy i hi').le _))).trans (tangent (le_max_right _ _) (hy i hi') hs)
  exact ⟨he.le, fun _ => he⟩

end PowerRanks
end Drum
end
