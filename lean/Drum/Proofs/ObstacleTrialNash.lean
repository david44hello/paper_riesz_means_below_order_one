-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialRecovery

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {t : ℝ}

open scoped FourierTransform

variable {f g w : Euc d → ℝ} {a δ r : ℝ}

def unitVol (d : ℕ) := vol (Metric.ball (0 : Euc d) 1)

theorem unitVol_nonneg (d : ℕ) : 0 ≤ unitVol d := ENNReal.toReal_nonneg

theorem fourier_split (hf : f ∈ testFunctions S) (hr : 0 < r) :
    r ^ 2 * mass f ≤ energy f +
      r ^ 2 * (r ^ d * unitVol d) * (∫ x, |f x|) ^ 2 := by
  let F := 𝓕 (toC f)
  let L := ∫ x, |f x|
  let A := Metric.ball (0 : Euc d) r
  have hA : volume A < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hvol : vol A = r ^ d * unitVol d := by
    have he : A = dilateSet r (Metric.ball (0 : Euc d) 1) := by
      ext x
      simp [A, dilateSet, Metric.mem_ball, norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr]
    rw [he, vol_dilateSet hr]
    rfl
  have hF (p : Euc d) : ‖F p‖ ≤ L := by
    unfold F
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [L, Circle.smul_def, toC]
  obtain ⟨hi, he⟩ := plancherel_core (toC_integrable hf) (toC_memLp hf)
  have hm : mass f = ∫ p, ‖F p‖ ^ 2 := by
    simpa [mass, toC, Real.norm_eq_abs, F] using he.symm
  obtain ⟨hj, hk⟩ := energy_eq_fourier hf
  let c := r ^ 2 * L ^ 2
  have hc : Integrable (A.indicator fun _ => c) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (integrableOn_const hA.ne)
  have hle : r ^ 2 * mass f ≤ energy f + ∫ p, A.indicator (fun _ => c) p := by
    rw [hm, hk, ← integral_const_mul, ← integral_add hj hc]
    refine integral_mono (hi.const_mul _) (hj.add hc) fun p => ?_
    change r ^ 2 * ‖F p‖ ^ 2 ≤ kin p * ‖F p‖ ^ 2 + A.indicator (fun _ => c) p
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF p) 2)
        (sq_nonneg r)).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [Set.indicator_of_notMem hp, add_zero]
    have hpr : r ≤ ‖p‖ := not_lt.mp (by simpa [A, Metric.mem_ball] using hp)
    have hpk : r ≤ 2 * Real.pi * ‖p‖ := hpr.trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi]))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hpk 2) (sq_nonneg _)
  rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul] at hle
  rw [← hvol]
  change _ ≤ energy f + r ^ 2 * vol A * L ^ 2
  change _ ≤ energy f + vol A * (r ^ 2 * L ^ 2) at hle
  linarith only [hle]

/-- The excess above a level, measured in L². -/
def excess (a : ℝ) (f : Euc d → ℝ) (x : Euc d) := max (|f x| - a) 0

theorem excess_nonneg (a : ℝ) (f : Euc d → ℝ) (x : Euc d) : 0 ≤ excess a f x :=
  le_max_right _ _

theorem excess_lp (ha : 0 ≤ a) (hf : MemLp f 2) : MemLp (excess a f) 2 := by
  have hm : AEStronglyMeasurable (excess a f) volume :=
    (show Continuous (fun y : ℝ => max (|y| - a) 0) by fun_prop).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  refine hf.of_le hm (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nonneg _ _ _), Real.norm_eq_abs]
  exact max_le (sub_le_self _ ha) (abs_nonneg _)

theorem mass_nn (f : Euc d → ℝ) : 0 ≤ mass f := integral_nonneg fun _ => sq_nonneg _

theorem excess_perturb (ha : 0 ≤ a) (hf : MemLp f 2) (hg : MemLp g 2) :
    mass (excess a f) ≤ 2 * mass (excess a g) + 2 * mass (f - g) := by
  have hi := (sqInt (excess_lp ha hg)).const_mul (2:ℝ)
  have hj := (sqInt (hf.sub hg)).const_mul (2:ℝ)
  unfold mass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  refine integral_mono (sqInt (excess_lp ha hf)) (hi.add hj) fun x => ?_
  have h : excess a f x ≤ excess a g x + |f x - g x| := by
    apply max_le
    · have he : |g x| - a ≤ excess a g x := le_max_left _ _
      linarith [abs_sub_abs_le_abs_sub (f x) (g x)]
    · exact add_nonneg (excess_nonneg _ _ _) (abs_nonneg _)
  change excess a f x ^ 2 ≤ 2 * excess a g x ^ 2 + 2 * (f x - g x) ^ 2
  nlinarith only [pow_le_pow_left₀ (excess_nonneg _ _ _) h 2,
    sq_nonneg (excess a g x - |f x - g x|), sq_abs (f x - g x)]

/-- A version of the small-support Poincaré estimate with the size
of the support controlled by the previous excess. -/
theorem small_support (hw : w ∈ testFunctions S) (hf : MemLp f 2)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hr : 0 < r)
    (hs : ∀ x, w x ≠ 0 → δ ≤ excess a f x)
    (hsmall : 2 * (r ^ d * unitVol d) * mass (excess a f) ≤ δ ^ 2) :
    r ^ 2 * mass w ≤ 2 * energy w := by
  have hw' := memTest hw
  have hab : MemLp (fun x => |w x|) 2 := hw'.abs
  have he := excess_lp ha hf
  have hCS : (l2Inner (excess a f) (fun x => |w x|)) ^ 2 ≤
      mass (excess a f) * mass w := by
    rw [← inner_eq he hab]
    have heq : mass (fun x => |w x|) = mass w := by simp [mass]
    have h' := norm_inner_le_norm (𝕜 := ℝ) (he.toLp _) (hab.toLp _)
    have hs' := pow_le_pow_left₀ (norm_nonneg _) h' 2
    rwa [Real.norm_eq_abs, sq_abs, mul_pow, norm_sq_eq, norm_sq_eq, heq] at hs'
  have hL : δ * (∫ x, |w x|) ≤ l2Inner (excess a f) (fun x => |w x|) := by
    have hi : Integrable (fun x => |w x|) :=
      (show Integrable w from hw.1.continuous.integrable_of_hasCompactSupport hw.2.1).abs
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul _) (he.integrable_mul hab) fun x => ?_
    by_cases hx : w x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_right (hs x hx) (abs_nonneg _)
  have hL' := (pow_le_pow_left₀ (mul_nonneg hδ.le
    (integral_nonneg fun x => abs_nonneg (w x))) hL 2).trans hCS
  rw [mul_pow] at hL'
  have hv := mul_nonneg (pow_nonneg hr.le d) (unitVol_nonneg d)
  have hbound : 2 * (r ^ d * unitVol d) * (∫ x, |w x|) ^ 2 ≤ mass w := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
    nlinarith only [mul_le_mul_of_nonneg_left hL' (mul_nonneg zero_le_two hv),
      mul_le_mul_of_nonneg_right hsmall (mass_nn w)]
  nlinarith only [fourier_split hw hr, mul_le_mul_of_nonneg_left hbound (sq_nonneg r)]

end ObstacleTrial
end Drum
end
