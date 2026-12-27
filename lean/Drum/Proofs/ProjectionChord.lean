-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionAverage

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Longitudinal integration

We work with the loss ab/(a+b), the difference between a and the
transfer. The entire chord calculation is performed at unit half-length
before a one-variable change of variables. -/

def debit (a b : ℝ) := a*b/(a+b)

theorem debitBounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ debit a b ∧ debit a b ≤ a := by
  unfold debit
  refine ⟨by positivity, ?_⟩
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem transferDebit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    transfer a b = a - debit a b := by
  unfold transfer debit
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  field_simp
  ring

theorem debitScale {m : ℝ} (hm : 0 < m) (a b : ℝ) :
    debit (m*a) (m*b) = m * debit a b := by
  unfold debit
  rw [← mul_add, show m*a*(m*b) = m * (m*(a*b)) by ring, mul_div_mul_left _ _ hm.ne']
  ring

def base (r : ℝ) := r*(2-r)
def displaced (x r : ℝ) := max ((x-r)*(2+x-r)) 0

theorem debitKernel {r x : ℝ} (hr : r ∈ Ioo (0:ℝ) 2) (hx : r < x) :
    debit (base r) (displaced x r) = MultiplierProof.kernel x r := by
  have hp := hr.1.trans hx
  have hd : 0 < 2 + x - r * 2 := by linarith [hr.2]
  unfold base displaced debit MultiplierProof.kernel
  rw [max_eq_left (mul_nonneg (sub_pos.mpr hx).le (by linarith)),
    show r*(2-r)+(x-r)*(2+x-r) = x * (2+x-r*2) by ring, mul_comm (2:ℝ) r]
  field_simp
  ring

theorem basicIntegral :
    (∫ r in Ioo (0:ℝ) 2, base r) = 4/3 := by
  have h := MultiplierProof.integralP 2 1 0
  rw [intervalEq (by norm_num)] at h
  unfold base
  norm_num [MultiplierProof.P] at h ⊢
  exact h

theorem chordIntegral {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in Ioo (0:ℝ) 2, debit (base r) (displaced x r)) =
      4/3 * chord (x^2/4) := by
  have h : (∫ r in Ioo (0:ℝ) 2, debit (base r) (displaced x r)) =
      ∫ r in Ioo (0:ℝ) 2, (Iio x).indicator (MultiplierProof.kernel x) r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    by_cases hl : r < x
    · rw [indicator_of_mem (show r ∈ Iio x from hl)]
      exact debitKernel hr hl
    rw [indicator_of_notMem (show r ∉ Iio x from hl), displaced,
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hr.2]))]
    simp [debit]
  have hs : Ioo 0 2 ∩ Iio x = Ioo 0 (min 2 x) := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio, lt_min_iff]
    tauto
  have he : 2 * Real.sqrt (x^2/4) = x := by
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx, show Real.sqrt 4 = 2 by norm_num]
    ring
  rw [h, setIntegral_indicator measurableSet_Iio, hs, ← intervalEq (le_min (by norm_num) hx)]
  unfold chord
  rw [he]
  change _ = 4/3 * (3/4 * ∫ r in (0:ℝ)..min 2 x, MultiplierProof.kernel x r)
  ring

theorem chordDifference {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    (∫ r in Ioo (0:ℝ) 2, debit (base r) (displaced x r) - c * base r) =
      4/3 * (chord (x^2/4) - c) := by
  have hb : IntervalIntegrable base volume 0 2 :=
    Continuous.intervalIntegrable (by unfold base; fun_prop) _ _
  have hi : IntervalIntegrable (fun r => debit (base r) (displaced x r)) volume 0 2 := by
    apply MultiplierProof.integrableBetween (by norm_num) (by unfold debit base displaced; fun_prop) hb
    intro r hr
    exact debitBounds (mul_nonneg hr.1.le (sub_pos.mpr hr.2).le) (le_max_right _ _)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 2)] at hb hi
  rw [integral_sub hi (Integrable.const_mul hb c), integral_const_mul, basicIntegral, chordIntegral hx]
  ring

def diff (c a b : ℝ) := debit a b - c * a
def line (δ c w t : ℝ) :=
  diff c (max (w - t^2) 0) (max ((t+δ)^2 - w) 0)

theorem diffScale {m : ℝ} (hm : 0 < m) (c a b : ℝ) :
    diff c (m*a) (m*b) = m * diff c a b := by
  rw [diff, debitScale hm, diff]
  ring

theorem lineSub {w r : ℝ} (hw : 0 < w) (hr : r ∈ Ioo (0:ℝ) 2) (δ c : ℝ) :
    line δ c w (Real.sqrt w * (1-r)) =
      w * diff c (base r) (displaced (δ/Real.sqrt w) r) := by
  have hh := Real.sqrt_pos.mpr hw
  have h1 : w - (Real.sqrt w * (1-r))^2 = w * base r := by
    unfold base
    rw [mul_pow, Real.sq_sqrt hw.le]
    ring
  have h2 : (Real.sqrt w * (1-r)+δ)^2 - w =
      w * ((δ/Real.sqrt w - r) * (2+δ/Real.sqrt w-r)) := by
    have he : Real.sqrt w * (1-r)+δ = Real.sqrt w * (1-r+δ/Real.sqrt w) := by
      rw [mul_add, mul_div_cancel₀ _ hh.ne']
    rw [he, mul_pow, Real.sq_sqrt hw.le]
    ring
  have hb : 0 ≤ base r := mul_nonneg hr.1.le (sub_pos.mpr hr.2).le
  unfold line displaced
  rw [h1, h2, max_eq_left (mul_nonneg hw.le hb), ← diffScale hw, mul_max_of_nonneg _ _ hw.le,
    mul_zero]

theorem lineIntegral {w δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ) (c : ℝ) :
    (∫ t, line δ c w t) =
      4/3 * w ^ ((3:ℝ)/2) * (chordAt δ w - c) := by
  have hh := Real.sqrt_pos.mpr hw
  let F := fun t : ℝ => line δ c w (Real.sqrt w * t)
  have hsc : (∫ t, line δ c w t) = Real.sqrt w * ∫ r, F (1-r) := by
    rw [integral_sub_left_eq_self]
    have h := Measure.integral_comp_smul volume (line δ c w) (Real.sqrt w)
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hh),
      F, mul_inv_cancel_left₀ hh.ne'] using congrArg (fun x => Real.sqrt w * x) h.symm
  have hs : ∀ r ∉ Ioo (0:ℝ) 2, F (1-r) = 0 := by
    intro r hr
    have hl : w - (Real.sqrt w * (1-r))^2 ≤ 0 := by
      rw [mul_pow, Real.sq_sqrt hw.le]
      apply sub_nonpos.mpr
      apply le_mul_of_one_le_right hw.le
      simp only [mem_Ioo, not_and_or, not_lt] at hr
      rcases hr with hr | hr <;> nlinarith
    unfold F line
    rw [max_eq_right hl]
    simp [diff, debit]
  have he : (∫ r, F (1-r)) = w * 4/3 * (chordAt δ w - c) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    have h1 := chordDifference (div_nonneg hδ hh.le) c
    rw [div_pow, Real.sq_sqrt hw.le, div_div, mul_comm w (4:ℝ)] at h1
    unfold chordAt
    rw [mul_div_assoc, mul_assoc, ← h1, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact lineSub hw hr δ c
  rw [hsc, he, show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.rpow_add hw, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

def transverse (δ c r : ℝ) :=
  if 1 - r^2 > 0 then 4/3 * (1 - r^2) ^ ((3:ℝ)/2) * (chordAt δ (1-r^2) - c) else 0

theorem lineAll {δ : ℝ} (hδ : 0 ≤ δ) (c r : ℝ) :
    (∫ t, line δ c (1-r^2) t) = transverse δ c r := by
  unfold transverse
  split_ifs with hw
  · exact lineIntegral hw hδ c
  · apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun t => ?_
    simp [line, diff, debit, max_eq_right (show 1-r^2-t^2 ≤ 0 by nlinarith)]

theorem centeredBeta {a : ℝ} (ha : 1 < a) (δ : ℝ) :
    (∫ w in Ioo (0:ℝ) 1, (chordAt δ w - (1-multiplier a δ)) * betaWeight a w) = 0 := by
  have hi : IntervalIntegrable (fun w => chordAt δ w * betaWeight a w) volume 0 1 := by
    convert MultiplierProof.densityInt ha (div_nonneg (sq_nonneg δ)
      (by norm_num : (0:ℝ) ≤ 4)) using 1
    funext w
    unfold chordAt MultiplierProof.density
    rw [div_div]
  have hb := MultiplierProof.betaInt ha
  have hp := MultiplierProof.betaMassPos ha
  rw [← intervalEq zero_le_one]
  simp_rw [sub_mul (chordAt δ _) (1-multiplier a δ)]
  rw [intervalIntegral.integral_sub hi (hb.const_mul _), intervalIntegral.integral_const_mul]
  unfold multiplier chordAt
  rw [ite_eq_right ha.ne', sub_sub_cancel, div_mul_cancel₀ _ hp.ne', sub_self]

theorem transversePower {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r * (r^2) ^ ((((n:ℝ)+1)-3)/2) = r^(n-1) := by
  rw [← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat, ← Real.rpow_natCast r (n-1), Nat.cast_sub hn, Nat.cast_one]
  have ht : 2 * (((n:ℝ)+1-3)/2) = (n:ℝ)-2 := by ring
  rw [ht, show (n:ℝ)-1 = 1 + ((n:ℝ)-2) by ring, Real.rpow_add hr, Real.rpow_one]

theorem transverseZero {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    let c := 1 - multiplier ((n:ℝ)+1) δ
    (∫ r in Ioi (0:ℝ), r^(n-1) * transverse δ c r) = 0 := by
  intro c
  let f := fun r : ℝ => 1-r^2
  let g := fun w => (chordAt δ w - c) * betaWeight ((n:ℝ)+1) w
  have dh (r : ℝ) (_ : r ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt f (-(2*r)) (Ioo 0 1) r := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using (((hasDerivAt_id' r).pow 2).const_sub 1)
  have hfi : InjOn f (Ioo 0 1) := by
    intro r hr s hs h
    unfold f at h
    nlinarith [hr.1, hs.1]
  have him : f '' Ioo 0 1 = Ioo 0 1 := by
    ext w
    constructor
    · rintro ⟨r, hr, rfl⟩
      unfold f
      exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1]⟩
    · intro hw
      have h1 := sub_pos.mpr hw.2
      have h2 := Real.sq_sqrt h1.le
      exact ⟨Real.sqrt (1-w), ⟨Real.sqrt_pos.mpr h1, by nlinarith [hw.1]⟩, by
        unfold f; rw [h2]; ring⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo dh hfi g
  rw [him] at h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : (∫ w in Ioo (0:ℝ) 1, g w) = 0 := centeredBeta (by linarith) δ
  rw [hz] at h
  calc
    _ = ∫ r in Ioi (0:ℝ), (Iio (1:ℝ)).indicator
        (fun r => r^(n-1)*transverse δ c r) r := by
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hr : r < 1
      · rw [indicator_of_mem (show r ∈ Iio (1:ℝ) from hr)]
      · rw [indicator_of_notMem (show r ∉ Iio (1:ℝ) from hr)]
        simp [transverse, show ¬(1-r^2 > 0) by nlinarith]
    _ = 2/3 * (∫ r in Ioo (0:ℝ) 1, |-(2*r)| • g (f r)) := by
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h1 : 0 < 1-r^2 := by nlinarith [hr.1, hr.2]
      dsimp only [transverse, g, f, betaWeight]
      rw [ite_eq_left h1, smul_eq_mul, abs_neg, abs_of_pos (mul_pos (by norm_num) hr.1),
        sub_sub_cancel, ← transversePower hn hr.1]
      ring
    _ = 0 := by rw [← h, mul_zero]

end Projection

end Drum
end
