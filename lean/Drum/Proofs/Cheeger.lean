-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksBase
public import Drum.Proofs.CheegerBrunnMinkowski

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Pointwise
noncomputable section
namespace Drum
open Classical

/-!
## The sharp L¹ test-function estimate

For each positive level of a smooth compactly supported test, enlarge the
superlevel set by a ball of radius r. Brunn–Minkowski and Bernoulli's
inequality give the same relative lower bound for the gain at every level.
Uniform continuity of the differential gives a common majorant for the
enlarged levels. Layer cake then cancels the zeroth-order integral, and the
arbitrary error in the slope can tend to zero.
-/

namespace Cheeger

variable {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem radius_pos (hU : IsFiniteVolOpen U) : 0 < volRadius U :=
  Real.rpow_pos_of_pos (div_pos hU.vol_pos (unitBall_example d).vol_pos) _

/-- The root of the volume of a ball, in the normalization used in the paper. -/
private theorem ball_root (hd : d ≠ 0) {r : ℝ} (hr : 0 < r) :
    vol (Metric.ball (0 : Euc d) r) ^ (d : ℝ)⁻¹ =
      r * unitBallVol d ^ (d : ℝ)⁻¹ := by
  unfold vol unitBallVol
  rw [Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    Real.mul_rpow (pow_nonneg hr.le _) ENNReal.toReal_nonneg,
    Real.pow_rpow_inv_natCast hr.le hd]

private theorem bm_root (hd : d ≠ 0) {A B : Set (Euc d)}
    (hA : A.Nonempty) (hAo : IsOpen A) (hAf : volume A < ⊤)
    (hB : B.Nonempty) (hBo : IsOpen B) (hBf : volume B < ⊤)
    (hf : volume (A + B) < ⊤) :
    vol A ^ (d : ℝ)⁻¹ + vol B ^ (d : ℝ)⁻¹ ≤ vol (A + B) ^ (d : ℝ)⁻¹ := by
  cases d with
  | zero => exact (hd rfl).elim
  | succ n =>
    have ho : IsOpen (A + B) := hAo.add_right
    have h := CheegerBM.brunn_minkowski_euclideanSpace
      hA hAo.measurableSet hB hBo.measurableSet ho.measurableSet
    have hp : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have h' := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp hf.ne) h
    rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp hAf.ne)
      (ENNReal.rpow_ne_top_of_nonneg hp hBf.ne)] at h'
    simpa only [vol, Nat.cast_succ, ENNReal.toReal_rpow] using h'

/-- A single positive thickening already gives the full first-order gain.
The bound is uniform over all open subsets of the ambient domain. -/
theorem volume_gain (hd : d ≠ 0) (hU : IsFiniteVolOpen U) {r : ℝ} (hr : 0 < r)
    {A : Set (Euc d)} (hA : IsOpen A) (hAU : A ⊆ U)
    (hs : A + Metric.ball 0 r ⊆ U) :
    (1 + d * (r / volRadius U)) * vol A ≤ vol (A + Metric.ball 0 r) := by
  by_cases ha : A.Nonempty
  · have hAf := (measure_mono hAU).trans_lt hU.2.2
    have hSf := (measure_mono hs).trans_lt hU.2.2
    have h := bm_root hd ha hA hAf ⟨0, Metric.mem_ball_self hr⟩ Metric.isOpen_ball
      Metric.isBounded_ball.measure_lt_top hSf
    rw [ball_root hd hr] at h
    have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
    have hR := radius_pos hU
    have hA0 : 0 ≤ vol A := ENNReal.toReal_nonneg
    have hS0 : 0 ≤ vol (A + Metric.ball 0 r) := ENNReal.toReal_nonneg
    have hsize : vol A ^ (d : ℝ)⁻¹ ≤ volRadius U * unitBallVol d ^ (d : ℝ)⁻¹ := by
      rw [volRadius, one_div, Real.div_rpow hU.vol_pos.le hω.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hω _).ne']
      exact Real.rpow_le_rpow hA0 (ENNReal.toReal_mono hU.2.2.ne (measure_mono hAU))
        (by positivity)
    have hg : (1 + r / volRadius U) * vol A ^ (d : ℝ)⁻¹ ≤
        vol (A + Metric.ball 0 r) ^ (d : ℝ)⁻¹ := by
      refine le_trans ?_ h
      rw [add_mul, one_mul]
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsize (by positivity :
        0 ≤ r / volRadius U)).trans_eq ?_)
      rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
    have hh := pow_le_pow_left₀ (by positivity) hg d
    rw [mul_pow, Real.rpow_inv_natCast_pow hA0 hd, Real.rpow_inv_natCast_pow hS0 hd] at hh
    exact (mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (by have := div_pos hr hR; linarith) d) hA0).trans hh
  · rw [Set.not_nonempty_iff_eq_empty.mp ha]
    simp [vol]

/-- Integrate a volume comparison for all positive superlevel sets on U. -/
private theorem integrate_levels (hU : IsFiniteVolOpen U) {f g : Euc d → ℝ}
    (hf : IntegrableOn f U) (hg : IntegrableOn g U)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t →
      c * vol ({x | t < f x} ∩ U) ≤ vol ({x | t < g x} ∩ U)) :
    c * (∫ x in U, f x) ≤ ∫ x in U, g x := by
  have hf' : 0 ≤ᵐ[volume.restrict U] f := ae_of_all _ hf0
  have hg' : 0 ≤ᵐ[volume.restrict U] g := ae_of_all _ hg0
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg0), ENNReal.ofReal_mul hc,
    ofReal_integral_eq_lintegral_ofReal hf hf', ofReal_integral_eq_lintegral_ofReal hg hg',
    lintegral_eq_lintegral_meas_lt _ hf' hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ hg' hg.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hfin (A : Set (Euc d)) : volume (A ∩ U) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt hU.2.2).ne
  have hh := ENNReal.ofReal_le_ofReal (h t ht)
  rw [ENNReal.ofReal_mul hc, vol, vol, ENNReal.ofReal_toReal (hfin _),
    ENNReal.ofReal_toReal (hfin _)] at hh
  rwa [Measure.restrict_apply' hU.1.measurableSet, Measure.restrict_apply' hU.1.measurableSet]

/-- The norm of the differential agrees with the coordinate definition. -/
theorem norm_fderiv (v : Euc d → ℝ) (x : Euc d) :
    ‖fderiv ℝ v x‖ = Real.sqrt (gradSq v x) := by
  let w := (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ v x)
  have hw : ‖w‖ = ‖fderiv ℝ v x‖ := (InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map _
  have hi (i : Fin d) : pd i v x = w i := by
    calc
      _ = ⟪w, EuclideanSpace.single i 1⟫ := InnerProductSpace.toDual_symm_apply.symm
      _ = _ := by simp [EuclideanSpace.inner_single_right]
  rw [← hw, ← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.norm_sq_eq]
  simp [gradSq, hi, Real.norm_eq_abs, sq_abs]

/-- For any prescribed slope error, all sufficiently close pairs satisfy the
one-sided mean value bound with the differential taken at the second point. -/
private theorem uniform_slope (hv : v ∈ testFunctions U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ → ∀ x y : Euc d, dist y x < r →
      v y ≤ v x + r * (‖fderiv ℝ v x‖ + δ) := by
  have hu := (hv.2.1.fderiv ℝ).uniformContinuous_of_continuous
    (hv.1.continuous_fderiv (by simp))
  obtain ⟨ρ, hρ, hclose⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ x y hy
  have hbound : ∀ z ∈ Metric.ball x r, ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ v x‖ + δ := by
    intro z hz
    have h := hclose ((Metric.mem_ball.mp hz).trans_le hrρ)
    rw [dist_eq_norm] at h
    linarith only [h, norm_sub_norm_le (fderiv ℝ v z) (fderiv ℝ v x)]
  have hm := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hv.1.differentiable (by simp) z) hbound
    (Metric.mem_ball_self hr) (Metric.mem_ball.mpr hy)
  rw [dist_eq_norm] at hy
  have hz := hm.trans (mul_le_mul_of_nonneg_left hy.le (by positivity))
  rw [Real.norm_eq_abs, mul_comm] at hz
  linarith only [(le_abs_self _).trans hz]

/-- Choose one radius valid for every positive level. Compact support keeps
all the enlarged sets in U, even when U is unbounded. -/
private theorem enlarged_levels (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t →
      ({x | t < max (v x) 0} ∩ U) + Metric.ball 0 r ⊆
        {x | t < max (v x) 0 + r * (‖fderiv ℝ v x‖ + δ)} ∩ U := by
  obtain ⟨ρ, hρ, hs⟩ := uniform_slope hv hδ
  obtain ⟨a, ha, haU⟩ := (show IsCompact (tsupport v) from hv.2.1).exists_thickening_subset_open
    hU.1 hv.2.2
  let r := min a ρ
  have hr : 0 < r := lt_min ha hρ
  refine ⟨r, hr, ?_⟩
  intro t ht
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hy' : t < v y := (lt_max_iff.mp hy.1).resolve_right ht.not_gt
  have hdist : dist (y + z) y < r := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hsup : y ∈ tsupport v := subset_tsupport v (Function.mem_support.mpr (ht.trans hy').ne')
  refine ⟨hy'.trans_le ?_, haU (Metric.mem_thickening_iff.mpr
    ⟨y, hsup, hdist.trans_le (min_le_left _ _)⟩)⟩
  have h := hs r hr (min_le_right _ _) (y + z) y (by rwa [dist_comm])
  exact h.trans (add_le_add_left (le_max_left _ _) _)

/-- Apply the volume gain to each level and cancel the positive step size. -/
private theorem with_error (hd : d ≠ 0) (hU : IsFiniteVolOpen U)
    (hv : v ∈ testFunctions U) {δ : ℝ} (hδ : 0 < δ) :
    d / volRadius U * (∫ x in U, v x) ≤
      (∫ x in U, ‖fderiv ℝ v x‖) + vol U * δ := by
  obtain ⟨r, hr, hs⟩ := enlarged_levels hU hv hδ
  let f := fun x => max (v x) 0
  let g := fun x => f x + r * (‖fderiv ℝ v x‖ + δ)
  have hvint : IntegrableOn v U :=
    (hv.1.continuous.integrable_of_hasCompactSupport hv.2.1).integrableOn
  have hf : IntegrableOn f U := Integrable.pos_part hvint
  have hD : IntegrableOn (fun x => ‖fderiv ℝ v x‖) U :=
    ((hv.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (hv.2.1.fderiv ℝ)).norm.integrableOn
  have hc : IntegrableOn (fun _ : Euc d => δ) U := integrableOn_const hU.2.2.ne
  have hinc : IntegrableOn (fun x => r * (‖fderiv ℝ v x‖ + δ)) U :=
    (hD.add hc).const_mul r
  have hg : IntegrableOn g U := hf.add hinc
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_right _ _
  have hg0 : ∀ x, 0 ≤ g x := fun x => add_nonneg (hf0 x) (by positivity)
  have hR := radius_pos hU
  have hlevel : ∀ t : ℝ, 0 < t →
      (1 + d * (r / volRadius U)) * vol ({x | t < f x} ∩ U) ≤ vol ({x | t < g x} ∩ U) := by
    intro t ht
    have ho : IsOpen ({x | t < f x} ∩ U) :=
      (isOpen_lt continuous_const (hv.1.continuous.max continuous_const)).inter hU.1
    refine (volume_gain hd hU hr ho inter_subset_right
      ((hs t ht).trans inter_subset_right)).trans ?_
    exact ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt hU.2.2).ne
      (measure_mono (hs t ht))
  have h := integrate_levels hU hf hg hf0 hg0 (by positivity) hlevel
  have he : (∫ x in U, g x) = (∫ x in U, f x) +
      r * ((∫ x in U, ‖fderiv ℝ v x‖) + vol U * δ) := by
    unfold g
    rw [integral_add hf hinc, integral_const_mul, integral_add hD hc,
      setIntegral_const, smul_eq_mul]
    rfl
  rw [he] at h
  refine (mul_le_mul_of_nonneg_left (integral_mono hvint hf (fun x => le_max_left _ _))
    (by positivity : 0 ≤ (d : ℝ) / volRadius U)).trans ?_
  apply le_of_mul_le_mul_left _ hr
  calc
    _ = d * (r / volRadius U) * (∫ x in U, f x) := by ring
    _ ≤ _ := by rw [add_mul, one_mul, add_le_add_iff_left] at h; exact h

/-- Sharp L¹ inequality for positive dimension, with no regularity of ∂U. -/
theorem test_bound (hd : d ≠ 0) (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) :
    (∫ x in U, v x) ≤ volRadius U / d * ∫ x in U, Real.sqrt (gradSq v x) := by
  have hR := radius_pos hU
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h : d / volRadius U * (∫ x in U, v x) ≤ ∫ x in U, ‖fderiv ℝ v x‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have he := with_error hd hU hv (div_pos hε hU.vol_pos)
    rwa [mul_div_cancel₀ _ hU.vol_pos.ne'] at he
  simp_rw [← norm_fderiv]
  refine le_of_mul_le_mul_left ?_ (div_pos hd' hR)
  rwa [← mul_assoc, div_mul_div_cancel₀ hR.ne', div_self hd'.ne', one_mul]

end Cheeger

/-- Sharp L¹ Poincaré bound used in the proof of the volume estimate in Section 7. -/
theorem cheeger_proof : PowerRanks.Cheeger := by
  intro d hd U hU v hv
  exact Cheeger.test_bound (by omega) hU hv

end Drum
end
