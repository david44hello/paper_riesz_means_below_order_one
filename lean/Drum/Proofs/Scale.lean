-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Heat
public import Drum.Proofs.Layer
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ} {U : Set (Euc d)} {E σ k : ℝ}

theorem freq_eq_deficit (U : Set (Euc d)) (σ : ℝ) (hk : 0 < k) :
    freq U σ k = deficit U σ (k^2) := by
  unfold freq deficit
  rw [← Real.rpow_natCast_mul hk.le, Nat.cast_ofNat, show 2 * ((d:ℝ)/2 + σ) = d + 2 * σ by ring]

theorem deficit_sqrt (U : Set (Euc d)) (σ : ℝ) (hE : 0 < E) :
    deficit U σ E = freq U σ (Real.sqrt E) := by
  rw [freq_eq_deficit U σ (Real.sqrt_pos.mpr hE), Real.sq_sqrt hE.le]

theorem dilate_open (hU : IsFiniteVolOpen U) (hk : 0 < k) : IsFiniteVolOpen (dilateSet k U) := by
  have h := vol_dilateSet hk U
  have hv : 0 < vol (dilateSet k U) := h.symm ▸ mul_pos (pow_pos hk d) hU.vol_pos
  exact ⟨hU.1.preimage (show Continuous (fun x : Euc d => k⁻¹ • x) by fun_prop), (ENNReal.toReal_pos_iff.mp hv).1,
    (ENNReal.toReal_pos_iff.mp hv).2⟩

theorem dilate_freq (hU : IsFiniteVolOpen U) (hk : 0 < k) (hσ : 0 < σ) :
    freq (dilateSet k U) σ 1 = k ^ d * freq U σ k := by
  have hne {A : Set (Euc d)} (hA : IsFiniteVolOpen A) : A ≠ ∅ := by
    rintro rfl
    simpa using hA.2.1
  have hr : rieszMean σ (dilateSet k U) 1 =
      (k ^ 2)⁻¹ ^ σ * rieszMean σ U (k ^ 2) := by
    rw [rieszMean, rieszMean, if_neg (hne (dilate_open hU hk)), if_neg (hne hU), ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [dirichletEig0_dilateSet hk, zpow_neg, zpow_two, ← sq]
    have hi : 0 < (k ^ 2)⁻¹ := by positivity
    rw [show 1 - (k ^ 2)⁻¹ * dirichletEig0 U j = (k ^ 2)⁻¹ * (k ^ 2 - dirichletEig0 U j)
        by rw [mul_sub, inv_mul_cancel₀ (by positivity)],
      ← mul_zero ((k ^ 2)⁻¹), ← mul_max_of_nonneg _ _ hi.le, Real.mul_rpow hi.le (le_max_right _ _),
      mul_zero]
  have hc := weylConst_pos hσ.le d
  unfold freq
  simp only [riesz, if_neg hσ.ne', one_pow, Real.one_rpow, mul_one, hr, vol_dilateSet hk,
    Real.inv_rpow (sq_nonneg k), Real.rpow_add hk, Real.rpow_natCast]
  rw [Real.rpow_mul hk.le, Real.rpow_ofNat]
  field_simp
  <;> ring

theorem weyl_one (d : ℕ) :
    weylConst 1 d = ((d:ℝ)/2 + 1)⁻¹ * weylConst 0 d := by
  unfold weylConst
  rw [add_zero, Real.Gamma_one, show 1 + 1 + (d:ℝ)/2 = (1 + (d:ℝ)/2) + 1 by ring,
    Real.Gamma_add_one (by positivity : 1 + (d:ℝ)/2 ≠ 0),
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, add_comm ((d:ℝ)/2) 1]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A logarithmic convexity estimate sufficient for the capped comparison.
This avoids a Jensen calculation on the unit ball. -/
theorem weyl_order_bound (d : ℕ) (hs : 0 < σ) (hs' : σ < 1) :
    weylConst σ d ≤ (1 + (d:ℝ)/2 + σ) ^ (1 - σ) * weylConst 1 d := by
  let q := 1 + (d:ℝ)/2
  have hq : 0 < q := by unfold q; positivity
  have hgs : Real.Gamma (1+σ) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (show 1 ∈ Set.Ioi (0:ℝ) by norm_num)
      (show 1 + 1 ∈ Set.Ioi (0:ℝ) by norm_num) (sub_nonneg.mpr hs'.le) hs.le (by ring)
    simp only [smul_eq_mul, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h
    rw [show (1-σ)*1+σ*(1+1) = 1+σ by ring] at h
    linarith
  have hg : Real.Gamma (q + 1) ≤ (q+σ) ^ (1-σ) * Real.Gamma (q+σ) := by
    have hqσ : 0 < q+σ := by positivity
    have h := Real.convexOn_log_Gamma.2 (show q+σ ∈ Ioi (0:ℝ) from hqσ)
      (show q+σ+1 ∈ Ioi (0:ℝ) by exact add_pos hqσ zero_lt_one)
      hs.le (sub_nonneg.mpr hs'.le) (by ring)
    simp only [smul_eq_mul, Function.comp_apply] at h
    rw [show σ*(q+σ)+(1-σ)*(q+σ+1) = q+1 by ring,
      Real.Gamma_add_one hqσ.ne', Real.log_mul hqσ.ne' (Real.Gamma_pos_of_pos hqσ).ne'] at h
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hqσ]
    linarith
  unfold weylConst
  rw [show 1 + σ + (d:ℝ)/2 = q + σ by unfold q; ring,
      show 1 + 1 + (d:ℝ)/2 = q + 1 by unfold q; ring, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, one_mul]
  change _ ≤ (q + σ) ^ (1 - σ) * _
  field_simp
  nlinarith [Real.Gamma_pos_of_pos (show 0 < q+1 by positivity)]

theorem primitive_bound (hheat : HeatComparison) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 ≤ E) (hE' : E ≤ 1) :
    (∫ x in (0:ℝ)..E, countGap U x) ≤
      7 * E ^ ((d:ℝ)/2) * (weylConst 1 d * freq U 1 1) := by
  have hw := weylConst_pos zero_le_one d
  have hl := loss_pos hd hU (timeScale_pos hd (σ := 1) zero_le_one zero_lt_one)
  have h1 := (hheat hd hU zero_lt_one le_rfl).1
  rcases hE.eq_or_lt with rfl | hE
  · rw [intervalIntegral.integral_same]
    have := hl.trans_le h1
    positivity
  rw [(primitive_gap hd hU hE).2, deficit_sqrt U _ hE, Real.rpow_add hE, Real.rpow_one]
  have ht := timeScale_pos hd (σ:=1) zero_le_one zero_lt_one
  have hi := (hheat hd hU (Real.sqrt_pos.mpr hE) (le_refl 1)).2.1 _ ht
  have hscale : timeScale d 1 (Real.sqrt E) = timeScale d 1 1 / E := by
    unfold timeScale
    rw [Real.sq_sqrt hE.le, one_pow, mul_one, mul_one]
    field_simp
  rw [hscale, mul_div_assoc', div_right_comm, mul_div_cancel_right₀ _ ht.ne'] at hi
  have hupper : E * freq U 1 (Real.sqrt E) ≤ 7 * freq U 1 1 := by
    calc
      _ ≤ E * ((1 + 6 / E) * loss U (timeScale d 1 1)) := mul_le_mul_of_nonneg_left hi hE.le
      _ = (E + 6) * loss U (timeScale d 1 1) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) h1 hl.le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hupper
    (show 0 ≤ weylConst 1 d * E ^ ((d:ℝ)/2) by positivity)]

end Drum
end
