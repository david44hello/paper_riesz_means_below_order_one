-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksExhaust
public import Drum.Proofs.ObstacleTrialLevel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-! A balanced vector in each two-dimensional trial space. On a continuous
path from v to −v avoiding zero, positive and negative sign sets cannot
both have more than half the domain volume. Each strict majority persists
locally, as witnessed by a compact subset. -/

namespace SignBalance

variable {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

def pos (v : Euc d → ℝ) : Set (Euc d) := {x | 0 < v x}

theorem pos_open (hv : Continuous v) : IsOpen (pos v) :=
  isOpen_lt continuous_const hv

theorem pos_sub (hv : v ∈ testFunctions U) : pos v ⊆ U :=
  fun _ hx => hv.2.2 (subset_tsupport v (show 0 < v _ from hx).ne')

theorem pos_disjoint (v : Euc d → ℝ) : Disjoint (pos v) (pos (-v)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  change 0 < v x at hx
  change 0 < -v x at hn
  linarith

theorem pos_add_le (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) :
    vol (pos v) + vol (pos (-v)) ≤ vol U := by
  have hn := (testFunctions U).neg_mem hv
  have h₁ := (measure_mono (pos_sub hv)).trans_lt hU.2.2
  have h₂ := (measure_mono (pos_sub hn)).trans_lt hU.2.2
  have h := measure_mono (union_subset (pos_sub hv) (pos_sub hn))
    (μ := (volume : Measure (Euc d)))
  rw [measure_union (pos_disjoint v) (pos_open hn.1.continuous).measurableSet] at h
  unfold vol
  rw [← ENNReal.toReal_add h₁.ne h₂.ne]
  exact ENNReal.toReal_mono hU.2.2.ne h

theorem majority_open (hU : IsFiniteVolOpen U) {w : ℝ → Euc d → ℝ}
    (hw : ∀ t, w t ∈ testFunctions U)
    (hc : Continuous (fun z : ℝ × Euc d => w z.1 z.2)) :
    IsOpen {t | vol U / 2 < vol (pos (w t))} := by
  have ht (t : ℝ) : volume (pos (w t)) ≠ ⊤ :=
    ((measure_mono (pos_sub (hw t))).trans_lt hU.2.2).ne
  have he (t : ℝ) : vol U / 2 < vol (pos (w t)) ↔
      ENNReal.ofReal (vol U / 2) < volume (pos (w t)) := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (ht t),
      ENNReal.toReal_ofReal (half_pos hU.vol_pos).le]
    rfl
  apply isOpen_iff_mem_nhds.mpr
  intro t h
  have hlt := (he t).mp h
  let K (n : ℕ) := {x | 1 / ((n : ℝ) + 1) ≤ w t x}
  have hKs (n : ℕ) : K n ⊆ pos (w t) :=
    fun x hx => lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1)) hx
  have hK (n : ℕ) : IsCompact (K n) :=
    (show IsCompact (tsupport (w t)) from (hw t).2.1).of_isClosed_subset
      (isClosed_le continuous_const (hw t).1.continuous)
      (fun x hx => subset_tsupport _ (show 0 < w t x from hKs n hx).ne')
  have hm : Monotone K := by
    intro n m hnm x hx
    exact le_trans (one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hnm) 1)) hx
  have hu : ⋃ n, K n = pos (w t) := by
    refine subset_antisymm (iUnion_subset hKs) ?_
    intro x hx
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (show 0 < w t x from hx))).exists
    exact mem_iUnion.mpr ⟨n, le_of_lt hn⟩
  have hl := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [hu] at hl
  obtain ⟨n, hn⟩ := (hl.eventually (lt_mem_nhds hlt)).exists
  have ho : IsOpen {z : ℝ × Euc d | 0 < w z.1 z.2} := isOpen_lt continuous_const hc
  obtain ⟨A, B, ha, _, hat, hb, hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (hK n) ho (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      change s = t at hs
      subst s
      exact hKs n hx)
  refine mem_of_superset (ha.mem_nhds (hat (mem_singleton t))) ?_
  intro s hs
  refine (he s).mpr (lt_of_lt_of_le hn (measure_mono ?_))
  exact fun x hx => hab (show (s, x) ∈ A ×ˢ B from ⟨hs, hb hx⟩)

theorem balance_path (hU : IsFiniteVolOpen U) {w : ℝ → Euc d → ℝ}
    (hw : ∀ t, w t ∈ testFunctions U)
    (hc : Continuous (fun z : ℝ × Euc d => w z.1 z.2)) (he : w 1 = -w 0) :
    ∃ t, vol (pos (w t)) ≤ vol U / 2 ∧ vol (pos (-(w t))) ≤ vol U / 2 := by
  let A := {t | vol U / 2 < vol (pos (w t))}
  let B := {t | vol U / 2 < vol (pos (-(w t)))}
  have ha : IsOpen A := majority_open hU hw hc
  have hb : IsOpen B := majority_open hU (w := fun t => -w t)
    (fun t => (testFunctions U).neg_mem (hw t)) hc.neg
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun t (ht : vol U / 2 < vol (pos (w t))) (hu :
      vol U / 2 < vol (pos (-(w t)))) => ?_
    linarith [pos_add_le hU (hw t)]
  by_contra h
  have hs : univ ⊆ A ∪ B := by
    intro t _
    by_cases ht : vol U / 2 < vol (pos (w t))
    · exact Or.inl ht
    exact Or.inr (lt_of_not_ge fun ht' => h ⟨t, le_of_not_gt ht, ht'⟩)
  have h₁ : (univ ∩ A).Nonempty := by
    rcases hs (mem_univ (0 : ℝ)) with h₀ | h₀
    · exact ⟨0, mem_univ _, h₀⟩
    · refine ⟨1, mem_univ _, ?_⟩
      change vol U / 2 < vol (pos (w 1))
      rw [he]
      exact h₀
  have hall := isPreconnected_univ.subset_left_of_subset_union ha hb hd hs h₁
  apply disjoint_left.mp hd (hall (mem_univ (1 : ℝ)))
  change vol U / 2 < vol (pos (-(w 1)))
  rw [he, neg_neg]
  exact hall (mem_univ _)

theorem exists_balanced (hU : IsFiniteVolOpen U)
    {V : Submodule ℝ (Euc d → ℝ)} (hV : V ≤ testFunctions U)
    (hdim : Module.finrank ℝ V = 2) :
    ∃ v ∈ V, v ≠ 0 ∧ vol (pos v) ≤ vol U / 2 ∧ vol (pos (-v)) ≤ vol U / 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq ℝ V hdim
  let c (t : ℝ) : V := (1 - 2*t) • b 0 + (t * (1 - t)) • b 1
  let w (t : ℝ) := (c t).val
  have hw (t : ℝ) : w t ∈ testFunctions U := hV (c t).property
  have hc : Continuous (fun z : ℝ × Euc d => w z.1 z.2) := by
    have h₀ : Continuous (b 0).val := (hV (b 0).property).1.continuous
    have h₁ : Continuous (b 1).val := (hV (b 1).property).1.continuous
    change Continuous (fun z : ℝ × Euc d =>
      (1 - 2*z.1) * (b 0).val z.2 + (z.1 * (1 - z.1)) * (b 1).val z.2)
    fun_prop
  have he : w 1 = -w 0 := by norm_num [w, c]
  obtain ⟨t, ht, ht'⟩ := balance_path hU hw hc he
  refine ⟨w t, (c t).property, ?_, ht, ht'⟩
  intro hz
  have h : c t = 0 := Subtype.ext hz
  have h₀ := congrArg (fun y => b.repr y 0) h
  have h₁ := congrArg (fun y => b.repr y 1) h
  simp [c, Module.Basis.repr_self] at h₀ h₁
  rcases h₁ with h₁ | h₁ <;> linarith

end SignBalance

end PowerRanks
end Drum
