-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsGrowth
public import Drum.Proofs.RecordsEta

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

theorem zero_identity (U : Set (Euc d)) (hE : 0 < E) :
    countGap U E = factor d 0 E * freq U 0 (Real.sqrt E) := by
  rw [freq_def U _ hE, mul_sub, mul_div_cancel₀ _ (fac_pos d le_rfl hE).ne']
  simp only [countGap, riesz, ite_true, factor, nu, add_zero]
  ring

theorem fac_zero_one (hE : 0 < E) :
    factor d 1 E = factor d 0 E * E / (nu d + 1) := by
  rw [fac_one hE, factor, add_zero]

theorem record_zero (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (hr : AtRecord U E) :
    freq U 1 (Real.sqrt E) / 8 ≤ freq U 0 (Real.sqrt E) := by
  have h : beta d / E ≤ countGap U E / H U E := sub_nonneg.mp hr.2
  rw [div_le_div_iff₀ hE (H_pos heat hd hU hE), zero_identity U hE,
    H_def U hE, fac_zero_one hE, beta] at h
  have hn := nu_pos hd
  have hf := fac_pos d (le_refl (0:ℝ)) hE
  field_simp at h
  linarith

theorem record_power (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (hr : AtRecord U E) (ht : 0 < t) (htE : t ≤ E) :
    H U t ≤ (t/E) ^ beta d * H U E := by
  have hp := H_pos heat hd hU hE
  have hh := hr.1 t ht htE
  unfold F at hh
  rw [← Real.log_le_log_iff (H_pos heat hd hU ht) (by positivity),
    Real.log_mul (by positivity) hp.ne', Real.log_rpow (div_pos ht hE), Real.log_div ht.ne' hE.ne']
  linarith

theorem idx_ratio (ht : 0 < t) (hE : 0 < E) :
    index U t = (t/E) ^ nu d * index U E := by
  unfold index
  rw [Real.div_rpow ht.le hE.le]
  have hp := Real.rpow_pos_of_pos hE (nu d)
  field_simp

theorem fac_ratio (σ : ℝ) (ht : 0 < t) (hE : 0 < E) :
    factor d σ t = (t/E) ^ (nu d + σ) * factor d σ E := by
  unfold factor
  rw [Real.div_rpow ht.le hE.le]
  have hp := Real.rpow_pos_of_pos hE (nu d+σ)
  field_simp

theorem left_loss (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (ht : 0 < t) (htE : t ≤ E) (hs : 0 ≤ σ) :
    freq U σ (Real.sqrt E) - (1 - (t/E) ^ (nu d+σ)) * vol U ≤
      (t/E) ^ (nu d+σ) * freq U σ (Real.sqrt t) := by
  have hE := ht.trans_le htE
  have hm := div_le_div_of_nonneg_right (riesz_mono hd hU hs htE) (fac_pos d hs hE).le
  have hr := Real.rpow_pos_of_pos (div_pos ht hE) (nu d+σ)
  rw [freq_def U _ hE, freq_def U _ ht, fac_ratio _ ht hE, mul_sub,
    mul_comm ((t/E) ^ (nu d+σ)) (factor d σ E), div_mul_eq_div_div, mul_div_cancel₀ _ hr.ne']
  linarith

theorem left_H (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (ht : 0 < t) (htE : t ≤ E) (hr : AtRecord U E) :
    (t/E) ^ (nu d+1) * freq U 1 (Real.sqrt t) ≤ freq U 1 (Real.sqrt E) := by
  have hE := ht.trans_le htE
  have he := record_power heat hd hU hE hr ht htE
  have hn := nu_pos hd
  have hb : 0 ≤ beta d := by unfold beta; positivity
  have hq := Real.rpow_le_one (div_pos ht hE).le ((div_le_one hE).mpr htE) hb
  have h := he.trans (mul_le_of_le_one_left (H_pos heat hd hU hE).le hq)
  rw [H_def U ht, H_def U hE, fac_ratio _ ht hE, mul_comm _ (factor d 1 E), mul_assoc] at h
  exact le_of_mul_le_mul_left h (fac_pos d zero_le_one hE)

theorem persist (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (ht : 0 < t) (htE : t ≤ E) (hr : AtRecord U E)
    (hx : index U E ≤ 16*N) (hy : (1-2*eta U N)*index U E ≤ index U t)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hrec : freq U 1 (Real.sqrt E) / 8 ≤ freq U σ (Real.sqrt E)) :
    freq U 1 (Real.sqrt t) / 17 ≤ freq U σ (Real.sqrt t) := by
  have hE := ht.trans_le htE
  have hi := idx_pos hU hE
  have hn : 0 < N := by linarith
  have hu := eta_upper hU hn
  have hp := div_pos ht hE
  have hq := (div_le_one hE).mpr htE
  rw [idx_ratio (U := U) ht hE] at hy
  have hlow := le_of_mul_le_mul_right hy hi
  have hν := nu_one hd
  have hr' : 1-2*eta U N ≤ t/E :=
    hlow.trans ((Real.rpow_le_rpow_of_exponent_ge hp hq hν).trans_eq (Real.rpow_one _))
  have hsq : 1 - 4*eta U N ≤ (t/E) ^ (nu d+σ) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hp hq
      (show nu d + σ ≤ nu d * (2:ℝ) by linarith)
    rw [Real.rpow_mul hp.le,Real.rpow_two] at hh
    refine le_trans ?_ hh
    nlinarith [sq_nonneg ((t/E)^nu d-1)]
  have hrel : 16 * (t/E) ^ (nu d+σ) ≤ 17 * (t/E) ^ (nu d+1) := by
    have he := Real.rpow_le_rpow_of_exponent_ge hp hq (show nu d ≤ nu d+σ by linarith)
    rw [Real.rpow_add hp (nu d) 1,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ 17*(t/E) by linarith)
      (Real.rpow_pos_of_pos hp (nu d)).le]
  have hsmall : (1-(t/E)^(nu d+σ)) * vol U ≤ freq U 1 (Real.sqrt E) / 16 := by
    linarith [mul_le_mul_of_nonneg_right hsq hU.vol_pos.le,eta_loss heat hd hU hE hx]
  have hf := left_loss hd hU ht htE hs
  have hg := left_H heat hd hU ht htE hr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (nu d+σ))
  linarith [mul_le_mul_of_nonneg_right hrel (freq_pos heat hd hU ht).le]

end Records
end Drum
end
