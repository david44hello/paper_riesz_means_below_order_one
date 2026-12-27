-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsCalculus

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

theorem idx_log (hU : IsFiniteVolOpen U) (hE : 0 < E) (ht : 0 < t) :
    Real.log (index U E / index U t) = nu d * (Real.log E - Real.log t) := by
  have h := mul_pos (weylConst_pos (le_refl (0 : ℝ)) d) hU.vol_pos
  unfold index
  rw [mul_div_mul_left _ _ h.ne', Real.log_div (Real.rpow_pos_of_pos hE _).ne'
    (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow hE, Real.log_rpow ht]
  ring

theorem F_growth (heat : HeatComparison) (cb : StrictCountBound)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (ht : 0 < t) (htE : t ≤ E)
    (hN : 0 < N) (hNt : N ≤ index U t) :
    F U E ≤ F U t + 64/N * (index U E - index U t) := by
  let B := fun x : ℝ => F U t + 64 * nu d * (Real.log x - Real.log t)
  have hB (x : ℝ) (hx : 0 < x) : HasDerivAt B (64 * nu d / x) x := by
    have h := ((((hasDerivAt_id' x).log hx.ne').sub_const (Real.log t)).const_mul
      (64 * nu d)).const_add (F U t)
    simpa only [B,mul_one_div] using! h
  have he : F U E ≤ B E := by
    refine image_le_of_deriv_right_le_deriv_boundary (f' := slopeF U)
      (a := t) (b := E) (B' := fun x => 64*nu d/x)
      (fun x hx => (F_cont heat hd hU (ht.trans_le hx.1)).continuousWithinAt)
      (fun x hx => F_right heat hd hU (ht.trans_le hx.1))
      (by simp [B]) (fun x hx => (hB x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hB x (ht.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx => slope_upper heat cb hd hU (ht.trans_le hx.1)) ⟨htE,le_rfl⟩
  have hi := idx_pos hU ht
  have hi' := idx_pos hU (ht.trans_le htE)
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_assoc, ← idx_log hU (ht.trans_le htE) ht]
  calc
    _ ≤ 64 * (index U E / index U t - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hi' hi)) (by norm_num)
    _ = 64 / index U t * (index U E - index U t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hN hNt) (sub_nonneg.mpr (idx_mono hd hU ht.le htE))

theorem heat_ratio (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (ht : 0 < t) (htE : t ≤ E) :
    H U t ≤ 7 * (t/E) ^ nu d * H U E := by
  have hE := ht.trans_le htE
  have hl := (heat (by omega : 1 ≤ d) hU (Real.sqrt_pos.mpr ht) (le_refl (1:ℝ))).2.1
    (scale d E) (scale_pos d hE)
  rw [time_def d ht, show 6 * scale d t / scale d E = 6 * E / t by
    unfold scale; field_simp] at hl
  have hnu := nu_pos hd
  have h := hl.trans (mul_le_mul_of_nonneg_left (heat_lower heat hd hU hE) (by positivity))
  have hle : t * freq U 1 (Real.sqrt t) ≤ 7 * E * freq U 1 (Real.sqrt E) := by
    refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by field_simp; linarith) (freq_pos heat hd hU hE).le
  rw [H_def U ht, H_def U hE, fac_one ht, fac_one hE, Real.div_rpow ht.le hE.le]
  have hw := weylConst_pos (le_refl (0:ℝ)) d
  have hp := Real.rpow_pos_of_pos hE (nu d)
  calc
    _ = (weylConst 0 d * t ^ nu d / (nu d+1)) * (t * freq U 1 (Real.sqrt t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp

theorem log_gap : 1/25 < (3:ℝ)/4 * Real.log (128/9) - Real.log 7 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < (7*(25/24))^4)
    (by norm_num : (7*((25:ℝ)/24))^4 < (128/9)^3)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (25/24)⁻¹)
  rw [Real.log_inv] at he
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem F_gap (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (ht : 0 < t) (htE : t ≤ E) (hidx : 128/9 ≤ index U E / index U t) :
    F U t < F U E - 1/25 := by
  have hE := ht.trans_le htE
  have hh := Real.log_le_log (H_pos heat hd hU ht) (heat_ratio heat hd hU ht htE)
  rw [Real.log_mul (by positivity) (H_pos heat hd hU hE).ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow (div_pos ht hE),
    Real.log_div ht.ne' hE.ne'] at hh
  have hi := Real.log_le_log (by norm_num : (0:ℝ)<128/9) hidx
  rw [idx_log hU hE ht] at hi
  have hν := nu_one hd
  have he := mul_nonneg (sub_nonneg.mpr hν) (sub_nonneg.mpr (Real.log_le_log ht htE))
  unfold F beta
  linarith [log_gap]

/-- The record inequality, with the nonnegative right slope at the crossing. -/
def AtRecord (U : Set (Euc d)) (E : ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ E → F U t ≤ F U E) ∧ 0 ≤ slopeF U E

theorem record_levels (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hN : 0 < N) {z : ℝ}
    (hz : z ∈ Ioo (F U (predict U (16*N))-1/25) (F U (predict U (16*N)))) :
    ∃ E : ℝ, 0 < E ∧ index U E ∈ Icc (9*N/8) (16*N) ∧ AtRecord U E ∧ F U E = z := by
  let a := predict U (9*N/8)
  let b := predict U (16*N)
  have ha : 0 < a := p_pos hU (by positivity)
  have hab : a ≤ b := p_mono hd hU (by positivity) (by linarith)
  have hia : index U a = 9*N/8 := idx_predict hd hU (by positivity)
  have hib : index U b = 16*N := idx_predict hd hU (by positivity)
  have hlo (t : ℝ) (ht : 0 < t) (hta : t ≤ a) : F U t < z := by
    refine (F_gap heat hd hU ht (hta.trans hab) ?_).trans hz.1
    rw [hib, le_div_iff₀ (idx_pos hU ht)]
    linarith [idx_mono hd hU ht.le hta]
  obtain ⟨E,hE,heq,hsmall,hs⟩ := first_crossing (F U) hab
    (fun x hx => F_cont heat hd hU (ha.trans_le hx.1)) (hlo a ha le_rfl) hz.2
  have hpos := ha.trans_le hE.1
  refine ⟨E,hpos,⟨hia ▸ idx_mono hd hU ha.le hE.1, hib ▸ idx_mono hd hU hpos.le hE.2⟩,
    ⟨?_,hs _ (F_right heat hd hU hpos)⟩,heq⟩
  intro t ht hte
  rw [heq]
  rcases le_total t a with ht'|ht'
  · exact (hlo t ht ht').le
  · exact hsmall _ ⟨ht',hte⟩

end Records
end Drum
end
