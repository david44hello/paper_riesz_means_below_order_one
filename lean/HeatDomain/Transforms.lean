-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Determine heat averages from resolvent averages by mixed products and Euler limits.
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HeatDomain

private def resMix (s : ℝ) (n : ℕ) (r z : ℝ) : ℝ :=
  ((1 + s * z)⁻¹) ^ n * (1 + r * z)⁻¹

private lemma resMix_measurable (s : ℝ) (n : ℕ) (r : ℝ) :
    Measurable (resMix s n r) := by
  unfold resMix
  fun_prop

private lemma norm_resMix_le_one {s r z : ℝ} (n : ℕ)
    (hs : 0 < s) (hr : 0 < r) (hz : 0 ≤ z) :
    ‖resMix s n r z‖ ≤ 1 := by
  have h (a : ℝ) (ha : 0 < a) : ‖(1 + a * z)⁻¹‖ ≤ 1 := by
    have hn : 0 ≤ (1 + a * z)⁻¹ := by positivity
    rw [Real.norm_of_nonneg hn]
    exact inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (mul_nonneg ha.le hz))
  unfold resMix
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖(1 + s * z)⁻¹‖ ^ n :=
      mul_le_of_le_one_right (by positivity) (h r hr)
    _ ≤ 1 := pow_le_one₀ (norm_nonneg _) (h s hs)

private lemma integral_resMix_step
    {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ z ∂ρ, 0 ≤ z)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (n : ℕ) :
    (r - s) * (∫ z, resMix s (n + 1) r z ∂ρ) =
      r * (∫ z, resMix s n r z ∂ρ) -
        s * (∫ z, resMix s n s z ∂ρ) := by
  have hi (u : ℝ) (hu : 0 < u) :
      Integrable (resMix s n u) ρ :=
    (integrable_const (1 : ℝ)).mono'
      (resMix_measurable s n u).aestronglyMeasurable
      (hρ.mono fun _ hz => norm_resMix_le_one n hs hu hz)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul,
    ← integral_sub ((hi r hr).const_mul r) ((hi s hs).const_mul s)]
  refine integral_congr_ae ?_
  filter_upwards [hρ] with z hz
  have hsr :
      (r - s) * ((1 + s * z)⁻¹ * (1 + r * z)⁻¹) =
        r * (1 + r * z)⁻¹ - s * (1 + s * z)⁻¹ := by
    have ha : 0 < 1 + s * z := by positivity
    have hb : 0 < 1 + r * z := by positivity
    field_simp [ha.ne', hb.ne']
    ring
  dsimp only [resMix]
  rw [pow_succ, mul_assoc (((1 + s * z)⁻¹) ^ n),
    mul_left_comm (r - s), hsr]
  ring

private lemma integral_eq_of_unit_limit
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z)
    (hν : ∀ᵐ z ∂ν, 0 ≤ z)
    (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hm : ∀ n, Measurable (F n))
    (hb : ∀ n z, 0 ≤ z → ‖F n z‖ ≤ 1)
    (hl : ∀ z, 0 ≤ z →
      Tendsto (fun n => F n z) atTop (𝓝 (g z)))
    (he : ∀ n, (∫ z, F n z ∂μ) = ∫ z, F n z ∂ν) :
    (∫ z, g z ∂μ) = ∫ z, g z ∂ν := by
  have L (ρ : Measure ℝ) [IsFiniteMeasure ρ]
      (hρ : ∀ᵐ z ∂ρ, 0 ≤ z) :
      Tendsto (fun n => ∫ z, F n z ∂ρ) atTop
        (𝓝 (∫ z, g z ∂ρ)) := by
    exact tendsto_integral_of_dominated_convergence
      (fun _ => (1 : ℝ))
      (fun n => (hm n).aestronglyMeasurable)
      (integrable_const _)
      (fun n => hρ.mono (hb n))
      (hρ.mono hl)
  exact tendsto_nhds_unique ((L μ hμ).congr he) (L ν hν)

theorem integral_exp_eq_of_resolvent_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ (Iio 0) = 0)
    (hν0 : ν (Iio 0) = 0)
    (h : ∀ s : ℝ, 0 < s →
      (∫ z, (1 + s * z)⁻¹ ∂μ) = ∫ z, (1 + s * z)⁻¹ ∂ν)
    {t : ℝ} (ht : 0 < t) :
    (∫ z, Real.exp (-t * z) ∂μ) =
      ∫ z, Real.exp (-t * z) ∂ν := by
  have supp (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0) :
      ∀ᵐ z ∂ρ, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using hρ
  have hμ := supp μ hμ0
  have hν := supp ν hν0

  have mixed (s : ℝ) (hs : 0 < s) (n : ℕ) :
      ∀ r : ℝ, s ≤ r →
        (∫ z, resMix s n r z ∂μ) =
          ∫ z, resMix s n r z ∂ν := by
    induction n with
    | zero =>
      intro r hr
      simpa only [resMix, pow_zero, one_mul] using
        h r (hs.trans_le hr)
    | succ n ih =>
      intro r hr
      let u (k : ℕ) : ℝ := r + 1 / ((k : ℝ) + 1)
      have hu (k : ℕ) : s < u k := by
        unfold u
        exact hr.trans_lt (lt_add_of_pos_right _ (by positivity))
      have hlim : Tendsto u atTop (𝓝 r) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := r)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine integral_eq_of_unit_limit hμ hν
        (fun k => resMix s (n + 1) (u k))
        (resMix s (n + 1) r)
        (fun k => resMix_measurable _ _ _)
        (fun k _ hz =>
          norm_resMix_le_one _ hs (hs.trans (hu k)) hz)
        ?_ ?_
      · intro z hz
        have hr0 : 0 < r := hs.trans_le hr
        have hd : 1 + r * z ≠ 0 := by positivity
        exact (((tendsto_const_nhds (x := (1 : ℝ))).add
          (hlim.mul_const z)).inv₀ hd).const_mul
            (((1 + s * z)⁻¹) ^ (n + 1))
      · intro k
        have hk : 0 < u k := hs.trans (hu k)
        apply mul_left_cancel₀ (sub_pos.mpr (hu k)).ne'
        rw [integral_resMix_step hμ hs hk n,
          integral_resMix_step hν hs hk n,
          ih (u k) (hu k).le, ih s le_rfl]

  let a (k : ℕ) : ℝ := t / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := by
    unfold a
    positivity
  refine integral_eq_of_unit_limit hμ hν
    (fun k => resMix (a k) k (a k))
    (fun z => Real.exp (-t * z))
    (fun k => resMix_measurable _ _ _)
    (fun k _ hz => norm_resMix_le_one k (ha k) (ha k) hz)
    ?_ (fun k => mixed (a k) (ha k) k (a k) le_rfl)
  intro z _
  have H := ((Real.tendsto_one_add_div_pow_exp (t * z)).comp
    (tendsto_add_atTop_nat 1)).inv₀ (Real.exp_pos (t * z)).ne'
  rw [neg_mul, Real.exp_neg]
  exact H.congr fun k => by
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
      resMix, a, div_mul_eq_mul_div]
    rw [← pow_succ, inv_pow]


end HeatDomain
