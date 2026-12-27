-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksCutoff
public import Drum.Proofs.PowerRanksErrors

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

theorem A_polynomial (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) {c Y : ℝ} (hY : 0 ≤ Y) (h1 : 1 ≤ M U)
    (hcoef : 3 * ((d : ℝ) + 2) ^ 2 ≤ 2 * c * (d : ℝ) ^ 2)
    (he : Y + c * Y ^ 2 ≤ X U) : Y ≤ A U := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hx := X_pos hU
  have hB : coef d (M U) ≤ c * X U := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le h1
      (show 2 / (d : ℝ) ≤ 1 from (div_le_one hd0).mpr hd')) (by positivity)).trans ?_
    rw [X, ← mul_assoc c]
    apply mul_le_mul_of_nonneg_right _ (M_pos hU).le
    unfold h; field_simp
    nlinarith only [hcoef]
  have hy := A_lower hc iso hd hU (div_nonneg hY hx.le) (by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (sq_nonneg _))).trans ?_
    field_simp
    nlinarith only [he])
  rwa [mul_div_cancel₀ _ hx.ne'] at hy

theorem one_le_M (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 1 ≤ X U) :
    1 ≤ M U :=
  hx.trans (mul_le_of_le_one_left (M_pos hU).le ((h_le hd).trans (by norm_num)))

theorem A_six (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) {Y : ℝ} (hY : 0 ≤ Y) (hx : 1 ≤ X U)
    (he : Y + 6 * Y ^ 2 ≤ X U) : Y ≤ A U := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact A_polynomial hc iso hd hU hY (one_le_M hd hU hx)
    (by nlinarith [sq_nonneg ((d : ℝ) - 2)]) he

theorem middle_range (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) (hx : 9 / 2 ≤ X U) (hx' : X U ≤ 6) :
    0.063 * X U < G U 1 := by
  have hy : 1 / 2 + 0.063 * X U + 1 / 1000 ≤ A U := by
    apply A_six hc iso hd hU (by linarith) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
  linarith [G_one hd hU]

theorem middle_three (hc : HeatComparison) (iso : Cheeger) (hd : 3 ≤ d)
    (hU : IsFiniteVolOpen U) (hx : 5 / 2 ≤ X U) (hx' : X U ≤ 9 / 2) :
    0.063 * X U < G U 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hy : 1 / 2 + 0.063 * X U + 1 / 1000 ≤ A U := by
    apply A_polynomial hc iso (by omega) hU (c := 25 / 6) (by linarith)
      (one_le_M (by omega) hU (by linarith))
    · nlinarith [sq_nonneg ((d : ℝ) - 3)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
  linarith [G_one (by omega) hU]

theorem large_parameter (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) (hx : 6 ≤ X U) :
    ∃ Y : ℝ, 0.9 ≤ Y ∧ X U = Y * (1 + 6 * Y) ∧ Y ≤ A U := by
  let Y := (Real.sqrt (1 + 24 * X U) - 1) / 12
  have hY : 0.9 ≤ Y := by
    have hl : (11.8 : ℝ) ≤ Real.sqrt (1 + 24 * X U) := by
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    unfold Y; linarith
  have he : X U = Y * (1 + 6 * Y) := by
    unfold Y; nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ 1 + 24 * X U)]
  exact ⟨Y, hY, he, A_six hc iso hd hU (by linarith) (by linarith) (by linarith)⟩

end PowerRanks
end Drum
end
