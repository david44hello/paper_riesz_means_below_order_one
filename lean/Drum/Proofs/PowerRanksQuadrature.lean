-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksCutoff

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

private def w (σ t : ℝ) := layer σ 1 t - σ * layer 1 1 t

private theorem w_int {σ : ℝ} (hs : 0 < σ) : IntervalIntegrable (w σ) volume 0 1 :=
  (layer_int hs 1).sub ((layer_int zero_lt_one 1).const_mul _)

private theorem w_pos {σ t : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ w σ t := by
  have he := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (sub_le_self 1 ht.1.le)
    (show σ - 1 ≤ 1 - 1 by linarith)
  unfold w layer
  rw [one_mul]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left he hs.le)

private theorem w_cut {σ x : ℝ} (hs : 0 < σ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..1, (Ici x).indicator (w σ) t) =
      (max (1-x) 0) ^ σ - σ * (max (1-x) 0) ^ (1 : ℝ) := by
  have hi {s : ℝ} (hs : 0 < s) : IntervalIntegrable ((Ici x).indicator (layer s 1)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (layer_int hs 1)).indicator measurableSet_Ici
  have he : (Ici x).indicator (w σ) = fun t =>
      (Ici x).indicator (layer σ 1) t - σ * (Ici x).indicator (layer 1 1) t := by
    ext t; by_cases ht : t ∈ Ici x <;> simp [ht, w]
  rw [he, intervalIntegral.integral_sub (hi hs) ((hi zero_lt_one).const_mul _),
    intervalIntegral.integral_const_mul, layer_cut hs zero_lt_one hx, layer_cut zero_lt_one zero_lt_one hx]

private theorem w_total {σ : ℝ} (hs : 0 < σ) : (∫ t in (0 : ℝ)..1, w σ t) = 1 - σ := by
  have he : (∫ t in (0 : ℝ)..1, w σ t) = ∫ t in (0 : ℝ)..1, (Ici 0).indicator (w σ) t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => (indicator_of_mem hx.1 _).symm
  rw [he, w_cut hs le_rfl]
  simp

private theorem w_weyl {σ : ℝ} (hs : 0 < σ) (U : Set (Euc d)) :
    (∫ t in (0 : ℝ)..1, w σ t * (M U * t ^ ((d : ℝ) / 2))) =
      weylConst σ d * vol U - σ * X U := by
  have hi {s : ℝ} (hs : 0 < s) :
      IntervalIntegrable (fun t => layer s 1 t * (M U * t ^ ((d : ℝ) / 2))) volume 0 1 :=
    (layer_int hs 1).mul_continuousOn
      (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by positivity))).continuousOn
  simp only [w, sub_mul, mul_assoc σ]
  rw [intervalIntegral.integral_sub (hi hs) ((hi zero_lt_one).const_mul _),
    intervalIntegral.integral_const_mul, M, layer_weyl d _ hs zero_lt_one,
    layer_weyl d _ zero_lt_one zero_lt_one, X_eq]
  simp

private theorem step_bound (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} (hm : M U ≤ m) :
    a * (M U * t ^ ((d : ℝ) / 2)) - a ≤
      ∑ j ∈ Finset.range m, (Ici (predict U ((j : ℝ) + 1))).indicator (fun _ => a) t := by
  let y := M U * t ^ ((d : ℝ) / 2)
  have hm0 := M_pos hU
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hy : 0 ≤ y := mul_nonneg hm0.le (Real.rpow_nonneg ht.1.le _)
  have hy' : y ≤ M U := mul_le_of_le_one_right hm0.le
    (Real.rpow_le_one ht.1.le ht.2.le (by positivity))
  have hu : ⌊y⌋₊ ≤ m := by exact_mod_cast (Nat.floor_le hy).trans (hy'.trans hm)
  have hp (i : ℕ) (hi : i ∈ Finset.range ⌊y⌋₊) : predict U ((i : ℝ) + 1) ≤ t := by
    rw [← Real.rpow_le_rpow_iff (P_pos hU (by positivity)).le ht.1.le
      (show (0 : ℝ) < d / 2 by positivity), P_inv hd hU (by positivity), div_le_iff₀ hm0, mul_comm]
    have hl : (i : ℝ) + 1 ≤ ⌊y⌋₊ := by exact_mod_cast Finset.mem_range.mp hi
    exact hl.trans (Nat.floor_le hy)
  calc
    _ ≤ ∑ _j ∈ Finset.range ⌊y⌋₊, a := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change a * y - a ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one y).le ha]
    _ ≤ ∑ j ∈ Finset.range ⌊y⌋₊, (Ici (predict U ((j : ℝ) + 1))).indicator (fun _ => a) t :=
      Finset.sum_le_sum fun i hi => le_of_eq (indicator_of_mem (show t ∈ Ici (predict U ((i : ℝ) + 1)) from hp i hi) (fun _ => a)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu)
      (fun j _ _ => indicator_nonneg (fun _ _ => ha) _)

/-- The residual (order σ minus σ times order one) costs at most 1 - σ.
This is the layer formulation of the monotone remainder quadrature. -/
theorem residual (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {σ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1) :
    weylConst σ d * vol U - σ * X U - (1 - σ) ≤ discrete U σ 1 - σ * discrete U 1 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (M U)
  have hp : 1 ≤ predict U m := by
    simpa only [P_M U hU] using P_mono hU (M_pos hU).le (Nat.cast_nonneg m) hm.le
  let f (j : ℕ) := (Ici (predict U ((j : ℝ) + 1))).indicator (w σ)
  have hi : ∀ j ∈ Finset.range m, IntervalIntegrable (f j) volume 0 1 := by
    intro j _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (w_int hs)).indicator measurableSet_Ici
  have hi' : IntervalIntegrable (fun t => ∑ j ∈ Finset.range m, f j t) volume 0 1 := by
    apply (IntervalIntegrable.sum (Finset.range m) hi).congr
    intro t _
    rw [Finset.sum_apply]
  have hw : IntervalIntegrable (fun t => w σ t * (M U * t ^ ((d : ℝ) / 2))) volume 0 1 :=
    (w_int hs).mul_continuousOn
      (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by positivity))).continuousOn
  rw [← w_weyl hs U, ← w_total hs, ← intervalIntegral.integral_sub hw (w_int hs)]
  refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hw.sub (w_int hs)) hi' ?_).trans_eq ?_
  · intro t ht
    have he := step_bound hd hU ht (w_pos hs hs' ht) hm.le
    simpa only [f, Set.indicator] using he
  · rw [intervalIntegral.integral_finsetSum hi, disc_sum hU hs hp, disc_sum hU zero_lt_one hp,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => w_cut hs (P_pos hU (by positivity)).le

theorem quadrature (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) :
    weylConst σ d * freq U σ 1 - 0.525 ≤ G U σ := by
  have hσ : 0 < σ := by linarith
  have hw := weylConst_pos hσ.le d
  have he := G_one hd hU
  rw [A_eq, G] at he
  rw [freq, one_pow, Real.one_rpow, mul_one, mul_sub, mul_div_cancel₀ _ hw.ne', G]
  linarith only [hs, residual hd hU hσ hs', mul_le_mul_of_nonneg_left he hσ.le]

end PowerRanks
end Drum
end
