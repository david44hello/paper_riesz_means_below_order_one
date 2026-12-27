-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingMoment
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Evaluation of beta tests using the scaled Euler integral. -/

variable {σ E a : ℝ}

theorem cutoff_integral (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ E) :
    (∫ y in Ioi x, cutoff σ E y * f y) =
      ∫ y in x..E, f y * (E-y)^(σ-1) := by
  have h : (fun y => cutoff σ E y * f y) =
      (Iio E).indicator (fun y => f y * (E-y)^(σ-1)) := by
    funext y
    by_cases hy : y < E
    · simp [cutoff, hy, mul_comm]
    · simp [cutoff, hy]
  rw [h, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo]

theorem cutoff_tail (hσ : 0 < σ) (x : ℝ) :
    IntegrableOn (cutoff σ E) (Ioi x) ∧
      (∫ y in Ioi x, cutoff σ E y) = (max (E-x) 0)^σ / σ := by
  rcases lt_or_ge x E with h | h
  · have he : (∫ y in Ioi x, cutoff σ E y) = (E-x)^σ / σ := by
      have H := cutoff_integral (σ := σ) (fun _ => 1) h.le
      simp only [mul_one, one_mul] at H
      rw [H, intervalIntegral.integral_comp_sub_left (fun y => y^(σ-1)) E, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero]
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by have := sub_pos.mpr h; positivity)), he⟩
  · have he : (cutoff σ E) =ᵐ[volume.restrict (Ioi x)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h' : ¬ y < E := (h.trans (le_of_lt (show x < y from hy))).not_gt
      simp [cutoff, h']
    rw [integral_congr_ae he, max_eq_right (sub_nonpos.mpr h), Real.zero_rpow hσ.ne']
    exact ⟨(integrable_zero _ _ _).congr he.symm, by simp⟩

theorem riesz_summable (hd : 1 ≤ d) {Y : Set (Euc d)} (hY : IsFiniteVolOpen Y)
    (hσ : 0 < σ) (E : ℝ) :
    Summable (fun j => (max (E - dirichletEig0 Y j) 0)^σ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 (dirichletEig0_tendsto_atTop hd hY) E)
  refine summable_of_ne_finset_zero (s := Finset.range N) ?_
  intro j hj
  rw [max_eq_right (sub_nonpos.mpr (hN _ (not_lt.mp (mt Finset.mem_range.mpr hj)))),
    Real.zero_rpow hσ.ne']

theorem cutoff_count (hd : 1 ≤ d) {Y : Set (Euc d)} (hY : IsFiniteVolOpen Y) (hσ : 0 < σ) :
    Paired (cutoff σ E) (fun x => dirichletCount Y x) (riesz Y σ E / σ) := by
  have hp (x : ℝ) : 0 ≤ cutoff σ E x := by
    unfold cutoff
    split
    · exact Real.rpow_nonneg (by linarith) _
    · exact le_rfl
  have h := count_pair hd hY hp (fun a _ => cutoff_tail hσ a)
    ((riesz_summable hd hY hσ E).div_const σ)
  rw [riesz, ite_eq_right hσ.ne', rieszMean, ite_eq_right (not_empty hY), ← tsum_div_const]
  exact h

theorem beta_integral (ha : 0 < a) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ x in (0:ℝ)..E, x^(a-1) * (E-x)^(σ-1)) =
      E^(a+σ-1) * (Real.Gamma a * Real.Gamma σ / Real.Gamma (a+σ)) := by
  apply Complex.ofReal_injective
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (a:ℂ)) (t := (σ:ℂ)) (by simpa) (by simpa)
  have hg : Complex.Gamma ((a:ℂ)+σ) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, hB, mul_div_cancel_left₀ _ hg,
    Complex.ofReal_cpow hE.le, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
    ← Complex.betaIntegral_scaled _ _ hE]
  rw [intervalIntegral.integral_of_le hE.le, intervalIntegral.integral_of_le hE.le,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_sub, Complex.ofReal_one]

theorem cutoff_moment (ha : -1 < a) (hσ : 0 < σ) (hE : 0 < E) :
    Paired (cutoff σ E) (fun x => x ^ a)
      (E^(a+σ) * (Real.Gamma (1+a) * Real.Gamma σ / Real.Gamma (1+a+σ))) := by
  have h := beta_integral (show 0 < 1 + a by linarith) hσ hE
  rw [show 1+a-1 = a by ring, show 1+a+σ-1 = a+σ by ring,
    ← cutoff_integral (fun y => y^a) hE.le] at h
  have ha' : 0 < 1+a := by linarith
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h⟩

theorem cutoff_weyl (m : ℕ) (hσ : 0 < σ) (hE : 0 < E) :
    Paired (cutoff σ E) (fun x => weylConst 0 m * x^((m:ℝ)/2)) (rieszNorm m σ E / σ) := by
  have h := (cutoff_moment (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    -1 < (m:ℝ)/2) hσ hE).scale (weylConst 0 m)
  apply h.trans_value
  have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < 1+(m:ℝ)/2)
  have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < 1+σ+(m:ℝ)/2)
  unfold rieszNorm weylConst
  rw [add_zero, Real.Gamma_one, show 1+(m:ℝ)/2+σ = 1+σ+(m:ℝ)/2 by ring,
    add_comm 1 σ, Real.Gamma_add_one hσ.ne']
  field_simp

theorem betaTests (hd : 1 ≤ d) : BetaTests d := by
  intro σ E hσ hE
  have hw := weylConst_pos hσ.le d
  constructor
  · have he : profile d = fun x => (1:ℝ)/4 * (weylConst 0 (d-1) * x^(((d-1:ℕ):ℝ)/2)) := by
      funext x; unfold profile; ring
    rw [he]
    apply ((cutoff_weyl (d-1) hσ hE).scale (1/4)).trans_value
    have h : (d:ℝ)/2 + σ = ((d-1:ℕ):ℝ)/2 + σ + 1/2 := by
      rw [Nat.cast_sub hd]; push_cast; ring
    unfold rieszNorm surfaceCoeff
    rw [h, Real.rpow_add hE _ (1/2), ← Real.sqrt_eq_rpow]
    field_simp
  · intro Y hY
    have h := ((cutoff_weyl d hσ hE).scale (vol Y)).sub (cutoff_count hd hY hσ)
    have he : countGap Y = fun x => vol Y * (weylConst 0 d * x^((d:ℝ)/2)) -
        dirichletCount Y x := by funext x; unfold countGap; ring
    rw [he]
    apply h.trans_value
    unfold rieszNorm deficit
    field_simp

end Moving
end Drum
end
