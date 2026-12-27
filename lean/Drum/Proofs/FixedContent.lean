-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.FixedScale

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### The resolvent determines every heat-content integral

A divided difference gives the integral of a product of resolvents. Coalesce
the parameters from above to obtain all positive integral powers. Finally
take the Euler limit. This avoids assuming uniqueness of a spectral measure.
-/

variable {μ ν : Measure ℝ} {s t : ℝ}

private def R (s z : ℝ) := (1 + s * z)⁻¹

private lemma R_bound (hs : 0 ≤ s) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ R s z ∧ R s z ≤ 1 := by
  have hp : 1 ≤ 1 + s * z := le_add_of_nonneg_right (mul_nonneg hs hz)
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hp), inv_le_one_of_one_le₀ hp⟩

private lemma Rpow_bound (hs : 0 ≤ s) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ‖R s z ^ n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (R_bound hs hz).1 _)]
  exact pow_le_one₀ (R_bound hs hz).1 (R_bound hs hz).2

private lemma Rprod_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ‖R s z ^ n * R t z‖ ≤ 1 := by
  rw [norm_mul, Real.norm_eq_abs (R t z), abs_of_nonneg (R_bound ht hz).1]
  exact (mul_le_of_le_one_left (R_bound ht hz).1 (Rpow_bound hs n hz)).trans
    (R_bound ht hz).2

private lemma Rprod_limit [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, 0 ≤ z) (hs : 0 < s) (n : ℕ) :
    Tendsto (fun t => ∫ z, R s z ^ n * R t z ∂μ) (𝓝[>] s)
      (𝓝 (∫ z, R s z ^ (n+1) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun t => ?_) ?_ (integrable_const _) ?_
  · unfold R
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hμ] with z hz
    exact Rprod_bound hs.le (hs.trans ht).le n hz
  · filter_upwards [hμ] with z hz
    rw [pow_succ]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] s) (𝓝 s) := nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.add (ht.mul_const z)).inv₀
      (by positivity : (1 : ℝ) + s * z ≠ 0)).const_mul _

private lemma Rprod_step [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, 0 ≤ z) (hs : 0 < s)
    (hst : s < t) (n : ℕ) :
    (t - s) * (∫ z, R s z ^ (n+1) * R t z ∂μ) =
      t * (∫ z, R s z ^ n * R t z ∂μ) - s * (∫ z, R s z ^ (n+1) ∂μ) := by
  have ht := hs.trans hst
  have hi : Integrable (fun z => R s z ^ n * R t z) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (hμ.mono fun z hz => Rprod_bound hs.le ht.le n hz)
    unfold R
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hj : Integrable (fun z => R s z ^ (n+1)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (hμ.mono fun z hz => Rpow_bound hs.le _ hz)
    unfold R
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.const_mul t) (hj.const_mul s)]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with z hz
  simp only [pow_succ, R]
  have h1 : 0 < 1 + t * z := by positivity
  have h2 : 0 < 1 + s * z := by positivity
  field_simp
  ring

private lemma Rprod_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z) (hν : ∀ᵐ z ∂ν, 0 ≤ z)
    (he : ∀ t : ℝ, 0 < t → (∫ z, R t z ∂μ) = ∫ z, R t z ∂ν) (hs : 0 < s) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] s, (∫ z, R s z ^ n * R t z ∂μ) = ∫ z, R s z ^ n * R t z ∂ν := by
  induction n with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using he t (hs.trans ht)
  | succ n ih =>
    have hpow := tendsto_nhds_unique_of_eventuallyEq
      (Rprod_limit hμ hs n) (Rprod_limit hν hs n) ih
    filter_upwards [ih, self_mem_nhdsWithin] with t het ht
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt (show s < t from ht)))
    rw [Rprod_step hμ hs ht n, Rprod_step hν hs ht n, het, hpow]

private lemma Rpow_limit [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, 0 ≤ z) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∫ z, R (t / n) z ^ n ∂μ) atTop
      (𝓝 (∫ z, Real.exp (-t * z) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => hμ.mono fun z hz => Rpow_bound (by positivity) n hz) ?_
  · unfold R
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [hμ] with z _
    simpa only [R, inv_pow, div_mul_eq_mul_div, neg_mul, Real.exp_neg] using
      (Real.tendsto_one_add_div_pow_exp (t * z)).inv₀ (Real.exp_pos _).ne'

/-- A scalar nonnegative spectrum is determined for heat-content purposes
by its resolvent at every positive time. -/
theorem heat_integral_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z) (hν : ∀ᵐ z ∂ν, 0 ≤ z)
    (he : ∀ s : ℝ, 0 < s → (∫ z, (1 + s * z)⁻¹ ∂μ) = ∫ z, (1 + s * z)⁻¹ ∂ν)
    (ht : 0 < t) : (∫ z, Real.exp (-t * z) ∂μ) = ∫ z, Real.exp (-t * z) ∂ν := by
  refine tendsto_nhds_unique_of_eventuallyEq (Rpow_limit hμ ht) (Rpow_limit hν ht) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hs : 0 < t / ((n+1 : ℕ) : ℝ) := by positivity
  exact tendsto_nhds_unique_of_eventuallyEq (Rprod_limit hμ hs n) (Rprod_limit hν hs n)
    (Rprod_eq hμ hν he hs n)

theorem resolves_heat (hU : IsFiniteVolOpen U) (hμ : Resolves U μ) (ht : 0 < t) :
    contentLoss U t = vol U - ∫ z, Real.exp (-t * z) ∂μ := by
  have hn : Resolves U (epsilon (Resolves U)) := epsilon_spec ⟨μ, hμ⟩
  have hfinite {ν : Measure ℝ} (hv : Resolves U ν) : IsFiniteMeasure ν :=
    ⟨hv.1.symm ▸ hU.2.2⟩
  have hpos {ν : Measure ℝ} (hv : Resolves U ν) : ∀ᵐ z ∂ν, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, Iio] using hv.2.1
  let _ := hfinite hn
  let _ := hfinite hμ
  unfold contentLoss
  rw [heat_integral_eq (hpos hn) (hpos hμ)
    (fun s hs => (hn.2.2 s hs).symm.trans (hμ.2.2 s hs)) ht]

def zoomMeasure (μ : Measure ℝ) (h : ℝ) (d : ℕ) :=
  ENNReal.ofReal (h ^ d)⁻¹ • μ.map (fun z => h ^ 2 * z)

theorem integral_zoomMeasure (hh : 0 < h) (μ : Measure ℝ) (d : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂zoomMeasure μ h d) = (h ^ d)⁻¹ * ∫ z, f (h ^ 2 * z) ∂μ := by
  rw [zoomMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map_of_stronglyMeasurable (by fun_prop) hf.stronglyMeasurable]

theorem resolves_zoom (hh : 0 < h) (hU : IsOpen U) (hμ : Resolves U μ) :
    Resolves (zoom U h) (zoomMeasure μ h d) := by
  have hm : Measurable (fun z : ℝ => h ^ 2 * z) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · rw [zoomMeasure, smul_apply, Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ, hμ.1]
    have he := Measure.addHaar_preimage_smul (volume : Measure (Euc d)) hh.ne' U
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at he
    unfold zoom dilateSet
    rw [inv_inv]
    exact he.symm
  · have he : (fun z : ℝ => h ^ 2 * z) ⁻¹' Iio 0 = Iio 0 := by
      ext z
      change h ^ 2 * z < 0 ↔ z < 0
      rw [← mul_zero (h ^ 2), mul_lt_mul_iff_right₀ (sq_pos_of_pos hh), mul_zero]
    rw [zoomMeasure, smul_apply, Measure.map_apply hm measurableSet_Iio, he,
      hμ.2.1, smul_zero]
  · intro s hs
    rw [vol_zoom hh, loss_zoom hh hU, ← mul_sub, hμ.2.2 _ (by positivity),
      integral_zoomMeasure hh μ d (by fun_prop)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    ring_nf

theorem contentLoss_zoom (hh : 0 < h) (hU : IsFiniteVolOpen U) (hμ : Resolves U μ)
    (ht : 0 < t) : contentLoss (zoom U h) t = (h ^ d)⁻¹ * contentLoss U (h ^ 2 * t) := by
  rw [resolves_heat (isFiniteVolOpen_zoom hU hh) (resolves_zoom hh hU.1 hμ) ht,
    resolves_heat hU hμ (by positivity), vol_zoom hh, integral_zoomMeasure hh μ d (by fun_prop),
    mul_sub]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  ring_nf

/-- The scalar spectral theorem on the constant vector. No uniqueness or
compatibility of the chosen measures is required. -/
def ResolventExistence : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∃ μ, Resolves U μ

end Fixed
end Drum
end
