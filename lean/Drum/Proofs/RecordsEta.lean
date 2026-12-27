-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsBasis

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

theorem neg_exp_le (hd : 2 ≤ d) : -(1:ℝ)/2 ≤ -1/d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left zero_le_one (by norm_num) hd')

theorem sqrt_bound (hd : 2 ≤ d) (hx : 1 ≤ x) :
    Real.sqrt x ≤ x * x ^ (-(1:ℝ)/d) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (neg_exp_le hd)
  have hx' : 0 < x := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hx'.le)
  rw [Real.sqrt_eq_rpow, show (1:ℝ)/2 = 1 + -1/2 by norm_num, Real.rpow_add hx', Real.rpow_one]

theorem eta_lower (pl : PredictLoss) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hN : 1 ≤ N) : N ^ (-(1:ℝ)/d) / 640 ≤ eta U N := by
  have hn : 0 < N := by linarith
  have h := pl hd hU (show 1 ≤ 16*N by linarith)
  have h16 : (1:ℝ)/4 ≤ (16:ℝ) ^ (-(1:ℝ)/d) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
      (neg_exp_le hd))
    rw [neg_div,Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hn.le] at h
  have hv := hU.vol_pos
  change _ ≤ loss U (scale d (predict U (16*N))) / (64*vol U)
  rw [le_div_iff₀ (by positivity : 0 < 64*vol U)]
  refine le_trans ?_ h
  have h' := mul_le_mul_of_nonneg_right h16
    (mul_pos (Real.rpow_pos_of_pos hn (-(1:ℝ)/d)) hv).le
  linarith

theorem eta_upper (hU : IsFiniteVolOpen U) (hN : 0 < N) :
    eta U N ≤ 1/64 := by
  have hv := hU.vol_pos
  unfold eta
  rw [div_le_iff₀ (by positivity : 0 < 64 * vol U)]
  have hl := loss_le_vol U (scale_pos d (p_pos hU (show 0 < 16*N by positivity))).le
  unfold scale at hl
  linarith

theorem eta_width (hd : 2 ≤ d) (hN : 2^24 ≤ N)
    (hl : N ^ (-(1:ℝ)/d)/640 ≤ eta U N) :
    2 ≤ N * eta U N := by
  have hn : 1 ≤ N := by linarith
  have hs : 1280 ≤ Real.sqrt N := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  linarith [sqrt_bound hd hn, mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ N)]

theorem eta_loss (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (hidx : index U E ≤ 16*N) :
    64 * eta U N * vol U ≤ freq U 1 (Real.sqrt E) := by
  have hp := p_mono hd hU (idx_pos hU hE).le hidx
  rw [predict_idx hd hU hE.le] at hp
  refine le_trans ?_ ((loss_anti U hE hp).trans (heat_lower heat hd hU hE))
  have hv := hU.vol_pos
  unfold eta scale
  apply le_of_eq
  field_simp

end Records
end Drum
end
