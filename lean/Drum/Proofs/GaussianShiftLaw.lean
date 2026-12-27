-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical ProbabilityTheory

namespace GaussianShift
variable {d : ℕ}

/-! ### A projected standard Gaussian at an independent exponential time

Use the product of the uniform measure on (0,1] and the standard Gaussian
on the ambient Euclidean space. The time is -log u. -/

abbrev normal (d : ℕ) := stdGaussian (Euc d)

theorem normal_cos (a : Euc d) :
    (∫ x, cos ⟪x, a⟫ ∂normal d) = exp (-(‖a‖ ^ 2) / 2) := by
  have hi : Integrable (fun x : Euc d => Complex.exp (↑⟪x, a⟫ * Complex.I)) (normal d) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simp
  have h := charFun_stdGaussian a
  rw [charFun_apply] at h
  have he := integral_re hi
  rw [h] at he
  change (∫ x, (Complex.exp (↑⟪x, a⟫ * Complex.I)).re ∂normal d) =
    (Complex.exp (-(↑‖a‖ : ℂ) ^ 2 / 2)).re at he
  simp_rw [Complex.exp_ofReal_mul_I_re] at he
  rw [he, ← Complex.ofReal_re (exp _), Complex.ofReal_exp]
  push_cast
  rfl

theorem normal_sq_int (d : ℕ) : Integrable (fun x : Euc d => ‖x‖ ^ 2) (normal d) := by
  have h : MemLp id 2 (normal d) := IsGaussian.memLp_two_id
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem normal_sq (d : ℕ) : (∫ x : Euc d, ‖x‖ ^ 2 ∂normal d) = (d : ℝ) := by
  have h : MemLp id 2 (normal d) := IsGaussian.memLp_two_id
  have hi (i : Fin d) : Integrable (fun x : Euc d => ‖x i‖ ^ 2) (normal d) := by
    refine (normal_sq_int d).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) _
  have he (i : Fin d) : (∫ x : Euc d, ‖x i‖ ^ 2 ∂normal d) = 1 := by
    let v : Euc d := EuclideanSpace.single i 1
    have hc := covarianceBilin_apply h v v
    rw [covarianceBilin_stdGaussian] at hc
    change ⟪v, v⟫ = _ at hc
    rw [real_inner_self_eq_norm_sq] at hc
    simpa [v, normal, integral_id_stdGaussian, EuclideanSpace.inner_single_left, sq] using hc.symm
  have hsq (x : Euc d) : ‖x‖ ^ 2 = ∑ i : Fin d, ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [he]
  simp

def transverse (e x : Euc d) : Euc d := x - ⟪x, e⟫ • e

theorem transverse_orthogonal {e : Euc d} (he : ‖e‖ = 1) (x : Euc d) :
    ⟪transverse e x, e⟫ = 0 := by
  simp [transverse, inner_sub_left, real_inner_smul_left, he]

theorem transverse_adj (e x y : Euc d) : ⟪transverse e x, y⟫ = ⟪x, transverse e y⟫ := by
  rw [transverse, transverse, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e y, mul_comm]

theorem transverse_sq {e : Euc d} (he : ‖e‖ = 1) (x : Euc d) :
    ‖transverse e x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, e⟫ ^ 2 := by
  rw [transverse, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform]

theorem uniform_ae : ∀ᵐ u ∂uniform, u ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem time_mean : (∫ u, -log u ∂uniform) = 1 := by
  rw [integral_neg, uniform, ← intervalIntegral.integral_of_le zero_le_one, integral_log]
  simp

theorem time_integrable : Integrable (fun u => -log u) uniform := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans time_mean)

theorem uniform_power {b : ℝ} (hb : 0 ≤ b) :
    (∫ u, u ^ b ∂uniform) = (1 + b)⁻¹ := by
  rw [uniform, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    one_rpow, zero_rpow (by positivity), sub_zero, add_comm b, one_div]

def scale (d : ℕ) : ℝ := ((d : ℝ) + 2) / 12

lemma scale_pos (d : ℕ) : 0 < scale d := by unfold scale; positivity

def amplitude (d : ℕ) (u : ℝ) : ℝ := √(2 * scale d * (-log u))

lemma amplitude_sq (d : ℕ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    amplitude d u ^ 2 = 2 * scale d * (-log u) := by
  have h := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have hs := scale_pos d
  exact Real.sq_sqrt (by positivity)

def sample (e : Euc d) (p : ℝ × Euc d) : Euc d := amplitude d p.1 • transverse e p.2

theorem sample_measurable (e : Euc d) : Measurable (sample e) := by
  unfold sample amplitude transverse
  fun_prop

abbrev joint (d : ℕ) := uniform.prod (normal d)

def law (e : Euc d) : Measure (Euc d) := (joint d).map (sample e)

instance (e : Euc d) : IsProbabilityMeasure (law e) := by
  constructor
  rw [law, Measure.map_apply (sample_measurable e) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

theorem perpendicular {e : Euc d} (he : ‖e‖ = 1) : ∀ᵐ z ∂law e, ⟪z, e⟫ = 0 := by
  rw [law, ae_map_iff (sample_measurable e).aemeasurable (by measurability)]
  exact Eventually.of_forall fun p => by
    rw [sample, real_inner_smul_left, transverse_orthogonal he, mul_zero]

/-- Young's inequality reduces the first moment to one expectation of
time and the second moment of the unprojected Gaussian. -/
theorem moment {e : Euc d} (he : ‖e‖ = 1) :
    Integrable (fun z => ‖z‖) (law e) ∧ (∫ z, ‖z‖ ∂law e) ≤ (d : ℝ) + 2 := by
  let M (p : ℝ × Euc d) := (2 * scale d * (-log p.1) + ‖p.2‖ ^ 2) / 2
  have ha := (time_integrable.const_mul (2 * scale d)).comp_fst (normal d)
  have hb := (normal_sq_int d).comp_snd uniform
  have hi : Integrable M (joint d) := (ha.add hb).div_const 2
  have hbound : ∀ᵐ p ∂joint d, ‖sample e p‖ ≤ M p := by
    have hu : ∀ᵐ p ∂joint d, p.1 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae uniform_ae
    filter_upwards [hu] with p hp
    rw [sample, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ amplitude d p.1 from Real.sqrt_nonneg _)]
    have hx := transverse_sq he p.2
    have hs := amplitude_sq d hp
    unfold M
    nlinarith only [sq_nonneg (amplitude d p.1 - ‖transverse e p.2‖), hx, hs,
      sq_nonneg ⟪p.2, e⟫]
  have hi' : Integrable (fun p => ‖sample e p‖) (joint d) := by
    refine hi.mono' (sample_measurable e).norm.aestronglyMeasurable ?_
    filter_upwards [hbound] with p hp
    rwa [norm_norm]
  constructor
  · rw [law, integrable_map_measure continuous_norm.aestronglyMeasurable
      (sample_measurable e).aemeasurable]
    exact hi'
  · rw [law, integral_map_of_stronglyMeasurable (sample_measurable e)
      continuous_norm.stronglyMeasurable]
    refine (integral_mono_ae hi' hi hbound).trans ?_
    rw [integral_prod M hi]
    have hm (u : ℝ) : (∫ x, M (u,x) ∂normal d) =
        (2 * scale d * (-log u) + (d : ℝ)) / 2 := by
      dsimp only [M]
      rw [integral_div, integral_add (integrable_const _) (normal_sq_int d), normal_sq,
        integral_const, probReal_univ, one_smul]
    simp_rw [hm]
    rw [integral_div, integral_add (time_integrable.const_mul _) (integrable_const _),
      integral_const_mul, time_mean, integral_const, probReal_univ, one_smul]
    unfold scale
    linarith [Nat.cast_nonneg (α := ℝ) d]

def symbol (e ξ : Euc d) (t : ℝ) := scale d * (t * ceR e ξ) ^ 2

theorem symbol_nonneg (e ξ : Euc d) (t : ℝ) : 0 ≤ symbol e ξ t :=
  mul_nonneg (scale_pos d).le (sq_nonneg _)

theorem cos_at_time {e : Euc d} (he : ‖e‖ = 1) (ξ : Euc d) (t : ℝ)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ x, cos (2 * π * ⟪t • sample e (u, x), ξ⟫) ∂normal d) = u ^ symbol e ξ t := by
  let a := (2 * π * t * amplitude d u) • transverse e ξ
  have heq (x : Euc d) : 2 * π * ⟪t • sample e (u, x), ξ⟫ = ⟪x, a⟫ := by
    dsimp only [sample, a]
    rw [real_inner_smul_left, real_inner_smul_left, transverse_adj, real_inner_smul_right]
    ring
  have hn : √(‖ξ‖ ^ 2 - ⟪ξ, e⟫ ^ 2) = ‖transverse e ξ‖ := by
    rw [← transverse_sq he, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [heq]
  rw [normal_cos, Real.rpow_def_of_pos hu.1]
  congr 1
  unfold a symbol ceR
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, amplitude_sq d hu, hn]
  ring

theorem cos_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) : Integrable (fun x => cos (f x)) μ :=
  (integrable_const (1 : ℝ)).mono' hf.cos.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- The transverse characteristic function in the cycle-frequency convention. -/
theorem cos_law {e : Euc d} (he : ‖e‖ = 1) (ξ : Euc d) (t : ℝ) :
    (∫ z, cos (2 * π * ⟪t • z, ξ⟫) ∂law e) = (1 + symbol e ξ t)⁻¹ := by
  have hm : Measurable (fun p => 2 * π * ⟪t • sample e p, ξ⟫) := by
    have h := sample_measurable e
    fun_prop
  have hi := cos_integrable (μ := joint d) hm
  rw [law, integral_map_of_stronglyMeasurable (sample_measurable e)
    ((by fun_prop : Continuous (fun z => cos (2 * π * ⟪t • z, ξ⟫))).stronglyMeasurable),
    integral_prod _ hi, ← uniform_power (symbol_nonneg e ξ t)]
  exact integral_congr_ae (uniform_ae.mono fun u hu => cos_at_time he ξ t hu)

end GaussianShift
end Drum
end
