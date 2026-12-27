-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialSmoothPDE

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

open scoped FourierTransform

namespace Interior

/-! Complexification of the weak equation, followed by testing against
a compact cutoff times a plane wave. No derivative is taken on f. -/

structure Cut (U : Set (Euc d)) (v : Euc d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ v
  compact : HasCompactSupport v
  inside : tsupport v ⊆ U

variable {f : Euc d → ℝ} {a : ℝ} {v w : Euc d → ℂ}

def diff (j : Fin d) (v : Euc d → ℂ) (x : Euc d) :=
  fderiv ℝ v x (EuclideanSpace.single j 1)

theorem Cut.diff (hv : Cut U v) (j : Fin d) : Cut U (diff j v) :=
  ⟨(hv.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
   hv.compact.fderiv_apply ℝ (EuclideanSpace.single j 1),
   (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans hv.inside⟩

def loc (f : Euc d → ℝ) (v : Euc d → ℂ) (x : Euc d) : ℂ := f x • v x

theorem Cut.int (hv : Cut U v) (hf : LocallyIntegrable f volume) :
    Integrable (loc f v) :=
  hf.integrable_smul_right_of_hasCompactSupport hv.smooth.continuous hv.compact

def pair (f : Euc d → ℝ) (v : Euc d → ℂ) := ∫ x, loc f v x

private theorem pair_proj (hv : Cut U v) (hf : LocallyIntegrable f volume)
    (T : ℂ →L[ℝ] ℝ) :
    T (pair f v) = ∫ x, f x * T (v x) := by
  rw [pair, ← T.integral_comp_comm (hv.int hf)]
  simp only [loc, map_smul, smul_eq_mul]

private theorem pd_proj (hv : Cut U v) (T : ℂ →L[ℝ] ℝ) (j : Fin d) :
    pd j (fun x => T (v x)) = fun x => T (diff j v x) := by
  funext x
  change fderiv ℝ (T ∘ v) x (EuclideanSpace.single j 1) = _
  rw [fderiv_comp x T.differentiableAt (hv.smooth.differentiable (by simp) x),
    T.fderiv]
  rfl

private theorem Cut.proj (hv : Cut U v) (T : ℂ →L[ℝ] ℝ) :
    T ∘ v ∈ testFunctions U :=
  ⟨T.contDiff.comp hv.smooth, hv.compact.comp_left (map_zero T),
   (tsupport_comp_subset (map_zero T) v).trans hv.inside⟩

theorem complex_weak (hf : LocallyIntegrable f volume) (he : WeakHelmholtz U a f)
    (hv : Cut U v) :
    (∑ j, pair f (diff j (diff j v))) = (-a) • pair f v := by
  have h (T : ℂ →L[ℝ] ℝ) :
      T (∑ j, pair f (diff j (diff j v))) = T ((-a) • pair f v) := by
    rw [map_sum, map_smul, smul_eq_mul, pair_proj hv hf]
    refine Eq.trans ?_ (he _ (hv.proj T))
    simp only [lap, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [pd_proj hv, pd_proj (hv.diff j), pair_proj ((hv.diff j).diff j) hf]
    · intro j _
      have hw := test_pd (test_pd (hv.proj T) j) j
      exact hf.integrable_smul_right_of_hasCompactSupport hw.1.continuous hw.2.1
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

/-- The character in Mathlib's Fourier convention. -/
def wave (p x : Euc d) : ℂ := Real.fourierChar (-⟪x, p⟫)

def freq (p : Euc d) (j : Fin d) : ℂ :=
  -2 * Real.pi * Complex.I * (p j : ℂ)

def modulate (p : Euc d) (v : Euc d → ℂ) (x : Euc d) := wave p x * v x

theorem smooth_wave (p : Euc d) : ContDiff ℝ ∞ (wave p) := by
  unfold wave
  simp_rw [Real.fourierChar_apply]
  have h : ContDiff ℝ ∞ (fun x => 2 * Real.pi * -⟪x, p⟫) :=
    contDiff_const.mul ((innerSL ℝ).flip p).contDiff.neg
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

theorem Cut.modulate (hv : Cut U v) (p : Euc d) : Cut U (modulate p v) := by
  refine ⟨(smooth_wave p).mul hv.smooth, hv.compact.mul_left (f := wave p), ?_⟩
  apply Subset.trans _ hv.inside
  apply closure_mono
  exact fun x hx => right_ne_zero_of_mul (show wave p x * v x ≠ 0 from hx)

private theorem diff_wave (p : Euc d) (j : Fin d) (x : Euc d) :
    diff j (wave p) x = freq p j * wave p x := by
  have h := Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x
    (EuclideanSpace.single j 1) p
  have hp : innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) p = p j := by
    change ⟪EuclideanSpace.single j (1 : ℝ), p⟫ = _
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  rw [hp] at h
  exact h

private theorem diff_modulate (hv : Cut U v) (p : Euc d) (j : Fin d) :
    diff j (modulate p v) =
      fun x => freq p j * modulate p v x + modulate p (diff j v) x := by
  funext x
  change fderiv ℝ (wave p * v) x (EuclideanSpace.single j 1) = _
  rw [fderiv_mul ((smooth_wave p).differentiable (by simp) x)
    (hv.smooth.differentiable (by simp) x)]
  change wave p x * diff j v x + v x * diff j (wave p) x = _
  rw [diff_wave]
  unfold modulate
  ring

private theorem diff_combo (hv : Cut U v) (hw : Cut U w) (c : ℂ) (j : Fin d) :
    diff j (fun x => c * v x + w x) = fun x => c * diff j v x + diff j w x := by
  funext x
  change fderiv ℝ ((fun x => c * v x) + w) x (EuclideanSpace.single j 1) = _
  have h := hv.smooth.differentiable (by simp) x
  rw [fderiv_add (h.const_mul c) (hw.smooth.differentiable (by simp) x), fderiv_const_mul h]
  rfl

private theorem pair_combo (hf : LocallyIntegrable f volume) (hv : Cut U v)
    (hw : Cut U w) (c : ℂ) :
    pair f (fun x => c * v x + w x) = c * pair f v + pair f w := by
  have he : loc f (fun x => c * v x + w x) =
      fun x => c * loc f v x + loc f w x := by
    funext x
    simp only [loc, Complex.real_smul]
    ring
  rw [pair, he, integral_add ((hv.int hf).const_mul _) (hw.int hf), integral_const_mul]
  rfl

theorem pair_modulate (f : Euc d → ℝ) (v : Euc d → ℂ) (p : Euc d) :
    pair f (modulate p v) = 𝓕 (loc f v) p := by
  rw [pair, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [loc, modulate, wave, Circle.smul_def, Complex.real_smul, smul_eq_mul]
  ring

private theorem pair_diff_twice (hf : LocallyIntegrable f volume)
    (hv : Cut U v) (p : Euc d) (j : Fin d) :
    pair f (diff j (diff j (modulate p v))) =
      freq p j ^ 2 * 𝓕 (loc f v) p +
      (2 * freq p j * 𝓕 (loc f (diff j v)) p + 𝓕 (loc f (diff j (diff j v))) p) := by
  have hu := hv.modulate p
  have hw := (hv.diff j).modulate p
  rw [diff_modulate hv, diff_combo hu hw, pair_combo hf (hu.diff j) (hw.diff j),
    diff_modulate hv, diff_modulate (hv.diff j), pair_combo hf hu hw,
    pair_combo hf hw (((hv.diff j).diff j).modulate p)]
  simp only [pair_modulate]
  ring

private theorem sum_sq_freq (p : Euc d) :
    ∑ j, freq p j ^ 2 = -(((2 * Real.pi * ‖p‖) ^ 2 : ℝ) : ℂ) := by
  have hp : ∑ j, (p j : ℂ)^2 = (‖p‖ : ℂ)^2 := by
    have h : ∑ j, (p j)^2 = ‖p‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    exact_mod_cast h
  simp only [freq, mul_pow, ← Finset.mul_sum, hp, Complex.I_sq]
  push_cast
  ring

/-- The local Fourier equation. The two error terms involve only derivatives
of the cutoff and at most one power of the frequency. -/
theorem fourier_eqn (hf : LocallyIntegrable f volume)
    (he : WeakHelmholtz U a f) (hv : Cut U v) (p : Euc d) :
    (((2 * Real.pi * ‖p‖) ^ 2 : ℝ) : ℂ) * 𝓕 (loc f v) p =
      (a : ℂ) * 𝓕 (loc f v) p +
      ∑ j, (2 * freq p j * 𝓕 (loc f (diff j v)) p +
        𝓕 (loc f (diff j (diff j v))) p) := by
  have h := complex_weak hf he (hv.modulate p)
  simp_rw [pair_diff_twice hf hv] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_sq_freq, pair_modulate,
    Complex.real_smul, Complex.ofReal_neg] at h
  linear_combination -h

end Interior

end UpperTrial

end Drum
end
