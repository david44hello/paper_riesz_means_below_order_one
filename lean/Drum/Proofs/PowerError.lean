-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-- Both one-variable errors underlying the discrete comparison, including the zero endpoint. -/
theorem power_errors (σ h z : ℝ) (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1)
    (hh : 0 < h) (hz : 0 ≤ z) :
    h ^ (1 - σ) * z ^ σ - z ≤ (1 - σ) * h / (Real.exp 1 * σ) ∧
    z - h ^ (1 - σ) * z ^ σ ≤ (1 - σ) * z ^ 2 / (Real.exp 1 * h) := by
  have hσ : 0 < σ := by linarith
  have h1σ : 0 ≤ 1 - σ := by linarith
  rcases hz.eq_or_lt with rfl | hz
  · rw [Real.zero_rpow hσ.ne']
    constructor
    · simp only [mul_zero, sub_zero]
      exact div_nonneg (mul_nonneg h1σ hh.le) (mul_pos (Real.exp_pos 1) hσ).le
    · simp
  · set x : ℝ := z / h
    have hx : 0 < x := div_pos hz hh
    set t : ℝ := Real.log x
    have hzx : z = h * Real.exp t := by
      dsimp only [t]
      rw [Real.exp_log hx]
      dsimp only [x]
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hh.ne', mul_one]
    have hpow : h ^ (1 - σ) * z ^ σ = h * Real.exp (σ * t) := by
      have hexp : h * Real.exp (σ * t) = Real.exp (Real.log h + σ * t) := by
        rw [Real.exp_add, Real.exp_log hh]
      rw [hexp, Real.rpow_def_of_pos hh, Real.rpow_def_of_pos hz, ← Real.exp_add]
      apply congrArg Real.exp
      dsimp only [t, x]
      rw [Real.log_div hz.ne' hh.ne']
      ring
    rw [hpow, hzx]
    constructor
    · have ha : (1 - σ) * t + 1 ≤ Real.exp ((1 - σ) * t) :=
        Real.add_one_le_exp ((1 - σ) * t)
      have hb : -(σ * t) ≤ Real.exp (-(σ * t) - 1) := by
        linarith [Real.add_one_le_exp (-(σ * t) - 1)]
      have hc : Real.exp (σ * t) * (-(σ * t)) ≤ (Real.exp 1)⁻¹ := by
        calc Real.exp (σ * t) * (-(σ * t))
            ≤ Real.exp (σ * t) * Real.exp (-(σ * t) - 1) :=
              mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
          _ = Real.exp (σ * t + (-(σ * t) - 1)) := (Real.exp_add _ _).symm
          _ = Real.exp (-1) := by apply congrArg Real.exp; ring
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hsum : Real.exp (σ * t) * Real.exp ((1 - σ) * t) = Real.exp t := by
        rw [← Real.exp_add]
        apply congrArg Real.exp
        ring
      have hd : Real.exp (σ * t) - Real.exp t =
          Real.exp (σ * t) * (1 - Real.exp ((1 - σ) * t)) := by
        rw [mul_sub, mul_one, hsum]
      have he : Real.exp (σ * t) * (1 - Real.exp ((1 - σ) * t)) ≤
          Real.exp (σ * t) * (-((1 - σ) * t)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith
      have hf : Real.exp (σ * t) * (-((1 - σ) * t)) =
          ((1 - σ) / σ) * (Real.exp (σ * t) * (-(σ * t))) := by
        rw [div_eq_mul_inv]
        calc Real.exp (σ * t) * (-((1 - σ) * t))
            = (Real.exp (σ * t) * (-((1 - σ) * t))) * (σ⁻¹ * σ) := by
              rw [inv_mul_cancel₀ hσ.ne', mul_one]
          _ = (1 - σ) * σ⁻¹ * (Real.exp (σ * t) * (-(σ * t))) := by ring
      have hg : ((1 - σ) / σ) * (Real.exp (σ * t) * (-(σ * t))) ≤
          ((1 - σ) / σ) * (Real.exp 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hc (div_nonneg h1σ hσ.le)
      have hh' : ((1 - σ) / σ) * (Real.exp 1)⁻¹ = (1 - σ) / (Real.exp 1 * σ) := by
        rw [eq_div_iff (mul_pos (Real.exp_pos 1) hσ).ne']
        simp only [div_eq_mul_inv]
        calc (1 - σ) * σ⁻¹ * (Real.exp 1)⁻¹ * (Real.exp 1 * σ)
            = (1 - σ) * (σ⁻¹ * σ) * ((Real.exp 1)⁻¹ * Real.exp 1) := by ring
          _ = (1 - σ) * 1 * 1 := by
              rw [inv_mul_cancel₀ hσ.ne', inv_mul_cancel₀ (Real.exp_pos 1).ne']
          _ = 1 - σ := by ring
      have h1 : Real.exp (σ * t) - Real.exp t ≤ (1 - σ) / (Real.exp 1 * σ) := by
        calc Real.exp (σ * t) - Real.exp t
            = Real.exp (σ * t) * (1 - Real.exp ((1 - σ) * t)) := hd
          _ ≤ Real.exp (σ * t) * (-((1 - σ) * t)) := he
          _ = ((1 - σ) / σ) * (Real.exp (σ * t) * (-(σ * t))) := hf
          _ ≤ ((1 - σ) / σ) * (Real.exp 1)⁻¹ := hg
          _ = (1 - σ) / (Real.exp 1 * σ) := hh'
      calc h * Real.exp (σ * t) - h * Real.exp t
          = h * (Real.exp (σ * t) - Real.exp t) := by ring
        _ ≤ h * ((1 - σ) / (Real.exp 1 * σ)) := mul_le_mul_of_nonneg_left h1 hh.le
        _ = (1 - σ) * h / (Real.exp 1 * σ) := by simp only [div_eq_mul_inv]; ring
    · have ha : -((1 - σ) * t) + 1 ≤ Real.exp (-((1 - σ) * t)) :=
        Real.add_one_le_exp (-((1 - σ) * t))
      have hb : t ≤ Real.exp t / Real.exp 1 := by
        have hsub := Real.add_one_le_exp (t - 1)
        rw [Real.exp_sub] at hsub
        linarith
      have hsum : Real.exp t * Real.exp (-((1 - σ) * t)) = Real.exp (σ * t) := by
        rw [← Real.exp_add]
        apply congrArg Real.exp
        ring
      have hd : Real.exp t - Real.exp (σ * t) =
          Real.exp t * (1 - Real.exp (-((1 - σ) * t))) := by
        rw [mul_sub, mul_one, hsum]
      have he : Real.exp t * (1 - Real.exp (-((1 - σ) * t))) ≤
          Real.exp t * ((1 - σ) * t) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
        linarith
      have hf : ((1 - σ) * Real.exp t) * t ≤
          ((1 - σ) * Real.exp t) * (Real.exp t / Real.exp 1) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg h1σ (Real.exp_pos t).le)
      have h2 : Real.exp t - Real.exp (σ * t) ≤ (1 - σ) * (Real.exp t) ^ 2 / Real.exp 1 := by
        calc Real.exp t - Real.exp (σ * t)
            = Real.exp t * (1 - Real.exp (-((1 - σ) * t))) := hd
          _ ≤ Real.exp t * ((1 - σ) * t) := he
          _ = ((1 - σ) * Real.exp t) * t := by ring
          _ ≤ ((1 - σ) * Real.exp t) * (Real.exp t / Real.exp 1) := hf
          _ = (1 - σ) * (Real.exp t) ^ 2 / Real.exp 1 := by simp only [div_eq_mul_inv]; ring
      calc h * Real.exp t - h * Real.exp (σ * t)
          = h * (Real.exp t - Real.exp (σ * t)) := by ring
        _ ≤ h * ((1 - σ) * (Real.exp t) ^ 2 / Real.exp 1) :=
            mul_le_mul_of_nonneg_left h2 hh.le
        _ = (1 - σ) * (h * Real.exp t) ^ 2 / (Real.exp 1 * h) := by
            rw [eq_div_iff (mul_pos (Real.exp_pos 1) hh).ne']
            simp only [div_eq_mul_inv]
            calc h * ((1 - σ) * (Real.exp t) ^ 2 * (Real.exp 1)⁻¹) * (Real.exp 1 * h)
                = (1 - σ) * (h * Real.exp t) ^ 2 * ((Real.exp 1)⁻¹ * Real.exp 1) := by ring
              _ = (1 - σ) * (h * Real.exp t) ^ 2 * 1 := by
                  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne']
              _ = (1 - σ) * (h * Real.exp t) ^ 2 := by ring

end Drum
end
