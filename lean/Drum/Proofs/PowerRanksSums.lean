-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksBase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

/-- An initial segment cut off at E, with equality excluded. -/
def Cut (U : Set (Euc d)) (E : ℝ) (n : ℕ) : Prop :=
  ∀ j, j < n ↔ dirichletEig0 U j < E

def xp (U : Set (Euc d)) (E : ℝ) (j : ℕ) : ℝ := max (E - predict U ((j : ℝ) + 1)) 0
def yp (U : Set (Euc d)) (E : ℝ) (j : ℕ) : ℝ := max (E - dirichletEig0 U j) 0

theorem nonempty (hU : IsFiniteVolOpen U) : U.Nonempty := by
  by_contra! he
  exact hU.2.1.ne' (by simp [he])

theorem cut_exists (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) : ∃ n, Cut U E n := by
  have h : ∃ n, E ≤ dirichletEig0 U n :=
    ((dirichletEig0_tendsto_atTop (by omega) hU).eventually (eventually_ge_atTop E)).exists
  refine ⟨Nat.find h, fun j => ⟨fun hj => lt_of_not_ge (Nat.find_min h hj), fun hj => ?_⟩⟩
  by_contra! hle
  exact hj.not_ge ((Nat.find_spec h).trans (dirichletEig0_mono (by omega) hU.1 (nonempty hU) hle))

theorem Cut.count {n : ℕ} {E : ℝ} (hn : Cut U E n) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) : n ≤ dirichletCount U E := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    apply (le_dirichletCount_iff_eig_le (by omega) hU (by omega)).2
    exact ((hn n).1 (Nat.lt_succ_self n)).le

theorem Cut.sum {n m : ℕ} {E σ : ℝ} (hn : Cut U E n) (hU : IsFiniteVolOpen U)
    (hs : 0 < σ) (hm : n ≤ m) :
    riesz U σ E = ∑ j ∈ Finset.range m, yp U E j ^ σ := by
  rw [riesz, ite_eq_right hs.ne', rieszMean, ite_eq_right (nonempty hU).ne_empty]
  apply tsum_eq_sum
  intro j hj
  have he := le_of_not_gt (mt (hn j).2 (not_lt.mpr (hm.trans (not_lt.mp (mt Finset.mem_range.mpr hj)))))
  rw [max_eq_right (sub_nonpos.mpr he), Real.zero_rpow hs.ne']

theorem Cut.sum_one {n : ℕ} {E : ℝ} (hn : Cut U E n) (hU : IsFiniteVolOpen U) :
    riesz U 1 E = (n : ℝ) * E - ∑ j ∈ Finset.range n, dirichletEig0 U j := by
  rw [hn.sum hU zero_lt_one le_rfl, ← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Real.rpow_one, yp, max_eq_left (sub_nonneg.mpr ((hn j).1 (Finset.mem_range.mp hj)).le)]

theorem disc_sum {m : ℕ} {E σ : ℝ} (hU : IsFiniteVolOpen U)
    (hs : 0 < σ) (hm : E ≤ predict U m) :
    discrete U σ E = ∑ j ∈ Finset.range m, xp U E j ^ σ := by
  rw [discrete, ite_eq_right hs.ne']
  apply tsum_eq_sum
  intro j hj
  have hle : (m : ℝ) ≤ j := by exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hj)
  have he := hm.trans (P_mono hU (show 0 ≤ (m : ℝ) by positivity) (by show (0 : ℝ) ≤ (j : ℝ) + 1; positivity)
    (by linarith))
  rw [max_eq_right (sub_nonpos.mpr he), Real.zero_rpow hs.ne']

theorem P_larger (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ E ≤ predict U m := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht : Tendsto (fun j : ℕ => predict U j) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 2 / (d : ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (M_pos hU))
  exact ((eventually_ge_atTop n).and (ht.eventually (eventually_ge_atTop E))).exists

theorem disc_partial (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) {σ : ℝ} (hs : 0 < σ) (n : ℕ) :
    ∑ j ∈ Finset.range n, xp U E j ^ σ ≤ discrete U σ E := by
  obtain ⟨m, hm, he⟩ := P_larger hd hU E n
  rw [disc_sum hU hs he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    (fun j _ _ => Real.rpow_nonneg (le_max_right _ _) _)

theorem partial_le_riesz (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) (n : ℕ) :
    (n : ℝ) * E - ∑ j ∈ Finset.range n, dirichletEig0 U j ≤ riesz U 1 E := by
  obtain ⟨m, hm⟩ := cut_exists hd hU E
  rw [hm.sum hU zero_lt_one (le_max_left m n)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right m n))
    (fun j _ _ => Real.rpow_nonneg (le_max_right _ _) _))
  rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Real.rpow_one]; exact le_max_left _ _

end PowerRanks
end Drum
end
