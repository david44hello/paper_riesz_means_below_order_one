-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingBeta
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A4. Weighted approximation of the singular beta kernel by Laplace tests.
First round the endpoint on a vanishing interval, then apply Weierstrass
to a continuous function of exp(-x). -/

variable {σ E : ℝ}

theorem weight_nonneg (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight d x := by
  unfold weight
  positivity

theorem weighted_integrable (hd : 1 ≤ d) (p : ℝ → ℝ)
    (h : ∀ a : ℝ, -1 < a → IntegrableOn (fun x => p x * x^a) (Ioi (0:ℝ))) :
    IntegrableOn (fun x => p x * weight d x) (Ioi 0) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  simp only [weight, mul_add]
  exact ((h _ (by linarith)).add (h _ (by linarith))).add
    (h _ (by linarith [Nat.cast_nonneg (α := ℝ) (d-1)]))

def rounded (σ E : ℝ) (n : ℕ) (x : ℝ) :=
  (max (E-x) 0)^σ / max (E-x) (1/((n:ℝ)+1))

theorem rounded_continuous (hσ : 0 < σ) (E : ℝ) (n : ℕ) : Continuous (rounded σ E n) := by
  unfold rounded
  apply Continuous.div
  · exact (Real.continuous_rpow_const hσ.le).comp (by fun_prop)
  · fun_prop
  · intro x
    exact (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'

theorem rounded_zero (hσ : 0 < σ) (n : ℕ) {x : ℝ} (h : E ≤ x) : rounded σ E n x = 0 := by
  rw [rounded, max_eq_right (sub_nonpos.mpr h), Real.zero_rpow hσ.ne', zero_div]

theorem rounded_le (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    0 ≤ rounded σ E n x ∧ rounded σ E n x ≤ cutoff σ E x := by
  by_cases h : x < E
  · have hx := sub_pos.mpr h
    rw [rounded, max_eq_left hx.le, cutoff, ite_eq_left h, Real.rpow_sub_one hx.ne']
    exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) hx (le_max_left _ _)⟩
  · simp [rounded_zero hσ n (not_lt.mp h), cutoff, h]

theorem rounded_eventually (hσ : 0 < σ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, rounded σ E n x = cutoff σ E x := by
  by_cases h : x < E
  · have hx := sub_pos.mpr h
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx)]
      with n hn
    rw [rounded, max_eq_left hx.le, max_eq_left (le_of_lt hn), cutoff,
      ite_eq_left h, Real.rpow_sub_one hx.ne']
  · exact Eventually.of_forall fun n => by simp [rounded_zero hσ n (not_lt.mp h), cutoff, h]

theorem poly_span (P : Polynomial ℝ) :
    LaplaceSpan (fun x => Real.exp (-x) * P.eval (Real.exp (-x))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, mul_add]
    exact .add hp hq
  | monomial n a =>
    have he : (fun x => Real.exp (-x) * (Polynomial.monomial n a).eval (Real.exp (-x))) =
        (fun x => a * kernel ((n:ℝ)+1) x) := by
      funext x
      rw [Polynomial.eval_monomial, ← Real.exp_natCast_mul, kernel,
        show -((n:ℝ)+1)*x = -x + n*(-x) by ring, Real.exp_add]
      ring
    rw [he]
    exact .smul _ (.test _ (by positivity))

theorem approximate_rounded (hσ : 0 < σ) (E : ℝ) (n : ℕ) :
    ∃ p : ℝ → ℝ, LaplaceSpan p ∧ Continuous p ∧
      ∀ x : ℝ, 0 < x → |rounded σ E n x - p x| ≤ Real.exp (-x) * (1/((n:ℝ)+1)) := by
  let z (y : ℝ) := max y (Real.exp (-E))
  have hz (y : ℝ) : 0 < z y := (Real.exp_pos _).trans_le (le_max_right _ _)
  have hz' : Continuous z := by unfold z; fun_prop
  let f (y : ℝ) := rounded σ E n (-Real.log (z y)) / z y
  have hf : Continuous f := ((rounded_continuous hσ E n).comp
    (hz'.log fun y => (hz y).ne').neg).div hz' fun y => (hz y).ne'
  have he (x : ℝ) : Real.exp (-x) * f (Real.exp (-x)) = rounded σ E n x := by
    unfold f z
    rcases le_total x E with h | h
    · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)), Real.log_exp, neg_neg,
        mul_div_cancel₀ _ (Real.exp_pos _).ne']
    · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg h)), Real.log_exp, neg_neg,
        rounded_zero hσ n le_rfl, rounded_zero hσ n h, zero_div, mul_zero]
  let g : C(Icc (0:ℝ) 1, ℝ) := ⟨fun y => f y, hf.comp continuous_subtypeVal⟩
  obtain ⟨P,hP⟩ := exists_polynomial_near_continuousMap 0 1 g (1/((n:ℝ)+1)) (by positivity)
  refine ⟨_, poly_span P, by fun_prop, ?_⟩
  intro x hx
  let y : Icc (0:ℝ) 1 := ⟨Real.exp (-x), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have H := (ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Icc 0 1) - g) y).trans hP.le
  change ‖P.eval (Real.exp (-x)) - f (Real.exp (-x))‖ ≤ _ at H
  rw [← he x, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using H) (Real.exp_pos _).le

theorem approximation (hd : 1 ≤ d) : Approximation d := by
  intro σ E hσ hE ε hε
  choose p hp hpc hpe using approximate_rounded hσ E
  let w (x : ℝ) := cutoff σ E x * weight d x + kernel 1 x * weight d x
  have hi : IntegrableOn w (Ioi 0) :=
    (weighted_integrable hd _ (fun _ ha => (cutoff_moment ha hσ hE).1)).add
      (weighted_integrable hd _ (fun _ ha => (kernel_moment ha zero_lt_one).1))
  let F (n : ℕ) (x : ℝ) := |cutoff σ E x - p n x| * weight d x
  have hm (n : ℕ) : Measurable (F n) := by
    have h : Measurable (p n) := (hpc n).measurable
    have hc : Measurable (cutoff σ E) := by
      unfold cutoff
      exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
    unfold F weight
    fun_prop
  have hb (n : ℕ) : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ‖F n x‖ ≤ w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hw := weight_nonneg d (show 0 < x from hx).le
    obtain ⟨h0, h1⟩ := rounded_le (E := E) hσ n x
    unfold F w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hw), ← add_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub_le _ (rounded σ E n x) _).trans ?_) hw
    rw [abs_of_nonneg (sub_nonneg.mpr h1), kernel, neg_one_mul]
    refine add_le_add (sub_le_self _ h0) ((hpe n x hx).trans ?_)
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have ht : Tendsto (fun n => ∫ x in Ioi (0:ℝ), F n x) atTop
      (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence w
      (fun n => (hm n).aestronglyMeasurable) hi hb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hw := weight_nonneg d (show 0 < x from hx).le
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      (Real.exp (-x))).mul_const (weight d x)
    rw [mul_zero, zero_mul] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) hw) ?_
    filter_upwards [rounded_eventually (E := E) hσ x] with n hn
    unfold F
    rw [← hn]
    exact mul_le_mul_of_nonneg_right (hpe n x hx) hw
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨p n, hp n, hi.mono' (hm n).aestronglyMeasurable (hb n), hn⟩

end Moving
end Drum
end
