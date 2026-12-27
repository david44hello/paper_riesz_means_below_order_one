-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseSampling

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

open scoped FourierTransform
variable {n : ℕ}

theorem weyl_zero_dim {a : ℝ} (ha : -1 < a) : weylConst a 0 = 1 := by
  have hh : 0 < 1 + a := by linarith
  simp [weylConst, (Real.Gamma_pos_of_pos hh).ne']

theorem volume_zero_dim : volume (univ : Set (Euc 0)) = 1 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
    (s := (univ : Set (Fin 0 → ℝ))) MeasurableSet.univ.nullMeasurableSet
  simpa [volume_pi, Measure.pi_univ] using h

def singletonSample : Sample 0 1 where
  p := fun _ => 0
  weight := fun _ => 1
  mem := fun _ => by simp
  nonneg := fun _ => zero_le_one

theorem sample_zero_dim {δ : ℝ} (hδ : 0 < δ) (K : Set (Euc 0)) :
    singletonSample.Accurate δ ∧ Sampling singletonSample K := by
  constructor
  · have h1 := weyl_zero_dim (by norm_num : (-1 : ℝ) < 1/2)
    have h2 := weyl_zero_dim (by norm_num : (-1 : ℝ) < -1/2)
    have h3 := weyl_zero_dim (by norm_num : (-1 : ℝ) < -3/4)
    have h4 := weyl_zero_dim (by norm_num : (-1 : ℝ) < -1/4)
    constructor <;> simp [h2,h3,h4,Sample.upper, Sample.sum, singletonSample, m0weight,
      m1weight, height, coordPhase]
    simpa using (h1.le.trans (le_add_of_nonneg_right hδ.le))
  · intro G _ _ _
    simp [Sample.sum, singletonSample, spectrum, coordPhase, integral_unique,
      Measure.real, volume_zero_dim]

def angular (n : ℕ) : Measure (Euc n) :=
  ENNReal.ofReal ((2 * π) ^ n)⁻¹ • volume

theorem angular_finite {K : Set (Euc n)} (hK : IsCompact K) : angular n K < ⊤ := by
  change ENNReal.ofReal ((2 * π) ^ n)⁻¹ * volume K < ⊤
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem spectrum_nonneg (G : Euc n → ℝ) (p : Euc n) : 0 ≤ spectrum G p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem fourier_spectrum {G : Euc n → ℝ} (hG : Continuous G) (hK : HasCompactSupport G)
    (p : Euc n) :
    spectrum G p = ‖𝓕 (fun y => (G y : ℂ)) ((2*π)⁻¹ • p)‖ ^ 2 := by
  let q := (2*π)⁻¹ • p
  let h := fun y : Euc n => Real.fourierChar (-⟪y, q⟫) • (G y : ℂ)
  have hc : Continuous h := by
    unfold h
    simp only [Circle.smul_def, Real.fourierChar_apply]
    fun_prop
  have hs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport G) from hK)
    intro x hx
    exact subset_tsupport G (fun he => hx (by simp [h, show G x = 0 from he]))
  have hi : Integrable h := hc.integrable_of_hasCompactSupport hs
  have hphase (y : Euc n) : 2 * π * -⟪y,q⟫ = -coordPhase p y := by
    rw [real_inner_comm, coordPhase]
    unfold q; rw [real_inner_smul_left]
    field_simp
  have hr : (∫ y, h y).re = ∫ y, G y * cos (coordPhase p y) := by
    change RCLike.re (∫ y, h y) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with y
    change (h y).re = _
    simp only [h, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hphase,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    simp [mul_comm]
  have hj : (∫ y, h y).im = -(∫ y, G y * sin (coordPhase p y)) := by
    change RCLike.im (∫ y, h y) = _
    rw [← integral_im hi, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    change (h y).im = _
    simp only [h, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hphase,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
    simp [mul_comm]
  rw [Real.fourier_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change spectrum G p = (∫ y, h y).re * _ + (∫ y, h y).im * _
  rw [hr, hj]
  unfold spectrum
  ring

theorem spectrum_total {G : Euc n → ℝ} (hG : Continuous G) (hK : HasCompactSupport G) :
    (∫ p, spectrum G p ∂angular n) = ∫ y, G y ^ 2 := by
  let H := fun y => (G y : ℂ)
  have hc : Continuous H := by unfold H; fun_prop
  have hs : HasCompactSupport H := hK.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hi : Integrable H := hc.integrable_of_hasCompactSupport hs
  have h2 : MemLp H 2 := hc.memLp_of_hasCompactSupport hs
  have he := (plancherel_core hi h2).2
  have hd := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc n))
    (fun ξ => ‖𝓕 H ξ‖ ^ 2) (show 0 ≤ 2 * π by positivity)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, he] at hd
  rw [angular, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp_rw [fourier_spectrum hG hK]
  rw [hd, inv_mul_cancel_left₀ (by positivity)]
  simp [H, Real.norm_eq_abs]

theorem spectrum_int {G : Euc n → ℝ} (hG : Continuous G) (hK : HasCompactSupport G) :
    Integrable (spectrum G) (angular n) := by
  by_cases he : G = 0
  · subst G; unfold spectrum; simp
  by_contra hi
  have hr := spectrum_total hG hK
  rw [integral_undef hi] at hr
  have hh : (fun y => G y ^ 2) ≠ 0 := by
    intro hz; apply he; ext y
    have h := congrFun hz y
    simpa using h
  have hc : Continuous (fun y => G y ^ 2) := hG.pow 2
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hh
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hK.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num))
    (fun _ => sq_nonneg _) hy).ne hr

end Transverse
end Drum
end
