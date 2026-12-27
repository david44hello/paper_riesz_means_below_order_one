-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsTails

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

theorem idx_nn (hU : IsFiniteVolOpen U) (ht : 0 ≤ t) : 0 ≤ index U t :=
  mul_nonneg (mul_pos (weylConst_pos le_rfl d) hU.vol_pos).le (Real.rpow_nonneg ht _)

theorem pred_le_iff (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 0 < x) (ht : 0 ≤ t) :
    predict U x ≤ t ↔ x ≤ index U t := by
  constructor
  · intro hp
    exact (idx_predict hd hU hx.le).symm.trans_le (idx_mono hd hU (p_pos hU hx).le hp)
  · intro hp
    exact (p_mono hd hU hx.le hp).trans_eq (predict_idx hd hU ht)

theorem pred_succ (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (j : ℕ) (ht : 0 ≤ t) :
    predict U ((j:ℝ)+1) ≤ t ↔ j < ⌊index U t⌋₊ := by
  rw [pred_le_iff hd hU (by positivity) ht, Nat.lt_iff_add_one_le, Nat.le_floor_iff (idx_nn hU ht)]
  push_cast
  rfl

theorem discrete_zero (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    discrete U 0 E = (⌊index U E⌋₊:ℝ) := by
  have hset : {j : ℕ | 1 ≤ j ∧ predict U j ≤ E} =
      ↑(Finset.Icc 1 ⌊index U E⌋₊ : Finset ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    by_cases hj : 1 ≤ j
    · have hp : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      rw [pred_le_iff hd hU hp hE.le,Nat.le_floor_iff (idx_nn hU hE.le)]
    · simp [hj]
  simp [discrete, hset]

/-- The same layer integral as for the spectral count, here for integer Weyl ranks. -/
theorem layer_floor (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) (hs : 0 < σ) :
    IntervalIntegrable (fun t => layer σ E t * (⌊index U t⌋₊:ℝ)) volume 0 E ∧
    (∫ t in (0:ℝ)..E, layer σ E t * (⌊index U t⌋₊:ℝ)) = discrete U σ E := by
  let s := Finset.range ⌊index U E⌋₊
  let f (j : ℕ) := (Ici (predict U ((j:ℝ)+1))).indicator (layer σ E)
  have hi (j : ℕ) (_ : j ∈ s) : IntervalIntegrable (f j) volume 0 E := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hE.le]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hE.le).mp
      (layer_int hs E)).indicator measurableSet_Ici
  have he : Set.EqOn (fun t => layer σ E t * (⌊index U t⌋₊:ℝ))
      (fun t => ∑ j ∈ s, f j t) (Set.uIcc 0 E) := by
    intro t ht
    rw [Set.uIcc_of_le hE.le] at ht
    have hsub := Nat.floor_mono (idx_mono hd hU ht.1 ht.2)
    have hfilter : s.filter (fun j : ℕ => predict U ((j:ℝ)+1) ≤ t) = Finset.range ⌊index U t⌋₊ := by
      ext j
      simp only [Finset.mem_filter,s,Finset.mem_range,pred_succ hd hU _ ht.1]
      exact ⟨And.right,fun h => ⟨h.trans_le hsub,h⟩⟩
    simp only [f, Set.indicator, Set.mem_Ici, ← Finset.sum_filter, hfilter,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,mul_comm]
  constructor
  · apply (IntervalIntegrable.sum s hi).congr
    intro t ht
    rw [Finset.sum_apply]
    exact (he (Set.uIoc_subset_uIcc ht)).symm
  · rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum hi,
      discrete, ite_eq_right hs.ne', tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun j _ => layer_cut hs hE (p_pos hU (by positivity)).le
    · intro j hj
      have hgt : E < predict U ((j:ℝ)+1) :=
        lt_of_not_ge fun h => hj (Finset.mem_range.mpr ((pred_succ hd hU j hE.le).mp h))
      rw [max_eq_right (sub_nonpos.mpr hgt.le), Real.zero_rpow hs.ne']

end Records
end Drum
end
