-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialSmoothFourier
public import Mathlib.Analysis.Distribution.TemperateGrowth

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

/-! Every application of the weak equation gains one power of decay.
The induction is uniform in the sense that all cutoffs are allowed, but
the constants may depend on the cutoff and on the order. -/

variable {f : Euc d → ℝ} {a : ℝ} {v : Euc d → ℂ}

private theorem freq_bound (p : Euc d) (j : Fin d) :
    ‖2 * freq p j‖ ≤ (1 + ‖p‖) * (4 * Real.pi) := by
  have h : ‖p j‖ ≤ ‖p‖ := PiLp.norm_apply_le p j
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [freq, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, h2,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h Real.pi_pos.le]

private theorem core_estimate (hf : LocallyIntegrable f volume)
    (he : WeakHelmholtz U a f) (hv : Cut U v) (p : Euc d) :
    ‖p‖ ^ 2 * ‖𝓕 (loc f v) p‖ ≤
      |a| * ‖𝓕 (loc f v) p‖ + (1 + ‖p‖) *
        ∑ j, (4 * Real.pi * ‖𝓕 (loc f (diff j v)) p‖ +
          ‖𝓕 (loc f (diff j (diff j v))) p‖) := by
  have hp : ‖p‖ ^ 2 ≤ (2 * Real.pi * ‖p‖) ^ 2 := by
    gcongr
    nlinarith [Real.pi_gt_three, norm_nonneg p]
  apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
  rw [← Real.norm_of_nonneg (sq_nonneg (2 * Real.pi * ‖p‖)), ← Complex.norm_real,
    ← norm_mul, fourier_eqn hf he hv]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_
    rw [mul_add, ← mul_assoc, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (freq_bound p j) (norm_nonneg _))
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))

private theorem gain {r A X E : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ A) (hx : 0 ≤ X)
    (h : r^2 * X ≤ A * X + (1+r) * E) :
    (1+r) * X ≤ 2 * ((1+A) * X + E) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
  have hh : 0 ≤ ((r-1)^2 + 2*r*(1+A))*X := by positivity
  linear_combination 2 * h + hh

theorem decay (hf : LocallyIntegrable f volume) (he : WeakHelmholtz U a f)
    (n : ℕ) (hv : Cut U v) :
    ∃ C : ℝ, ∀ p : Euc d, (1 + ‖p‖)^n * ‖𝓕 (loc f v) p‖ ≤ C := by
  induction n generalizing v with
  | zero =>
    exact ⟨∫ x, ‖loc f v x‖, fun p => by
      rw [pow_zero, one_mul]
      exact Real.norm_fourier_le_integral_norm _ _⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih hv
    choose B hB using fun j => ih (hv.diff j)
    choose D hD using fun j => ih ((hv.diff j).diff j)
    refine ⟨2 * ((1 + |a|) * C + ∑ j, (4 * Real.pi * B j + D j)), fun p => ?_⟩
    have h := gain (norm_nonneg p) (abs_nonneg a) (norm_nonneg _) (core_estimate hf he hv p)
    rw [pow_succ, mul_assoc]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + ‖p‖)^n)).trans
    rw [mul_left_comm _ (2 : ℝ), mul_add, mul_left_comm _ (1 + |a|), Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine add_le_add (mul_le_mul_of_nonneg_left (hC p) (by positivity)) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_add, mul_left_comm _ (4 * Real.pi)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB j p) (by positivity)) (hD j p)

theorem moments (hf : LocallyIntegrable f volume) (he : WeakHelmholtz U a f)
    (hv : Cut U v) (n : ℕ) :
    Integrable (fun p => ‖p‖ ^ n * ‖𝓕 (loc f v) p‖) := by
  have hc : Continuous (𝓕 (loc f v)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc d)) Real.continuous_fourierChar
      continuous_inner (hv.int hf)
  obtain ⟨C,hC⟩ := decay hf he (n + (volume : Measure (Euc d)).integrablePower) hv
  refine integrable_of_le_of_pow_mul_le (Real.norm_fourier_le_integral_norm _)
    (C₂ := C) ?_ hc.aestronglyMeasurable
  intro p
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg p)
    (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)) (hC p)

/-- All orders of differentiation under the inverse Fourier integral. -/
theorem smooth_inverse (hf : LocallyIntegrable f volume) (he : WeakHelmholtz U a f)
    (hv : Cut U v) : ContDiff ℝ ∞ (𝓕⁻ (𝓕 (loc f v))) := by
  have h : ContDiff ℝ ∞ (𝓕 (𝓕 (loc f v))) :=
    Real.contDiff_fourier (N := ⊤) (fun n _ => moments hf he hv n)
  have hinv : 𝓕⁻ (𝓕 (loc f v)) = (𝓕 (𝓕 (loc f v))) ∘ Neg.neg :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [hinv]
  exact h.comp contDiff_neg

end Interior

end UpperTrial

end Drum
end
