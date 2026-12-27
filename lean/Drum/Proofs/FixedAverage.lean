-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedPartition
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Rotation-invariant averaging and discrete variation bounds -/

def ball (d : ℕ) := Metric.ball (0 : Euc d) 1

def beta (d : ℕ) : ℝ :=
  ∫ z in ball d, |if hd : 0 < d then z ⟨0, hd⟩ else 0|

theorem int_ball {f : Euc d → ℝ} (hf : Continuous f) : IntegrableOn f (ball d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

theorem avg_unit (hd : 0 < d) (v : Euc d) (hv : ‖v‖ = 1) :
    (∫ z in ball d, |⟪z, v⟫|) = beta d := by
  let e : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let R : Euc d ≃ₗᵢ[ℝ] Euc d := (Submodule.span ℝ {v - e})ᗮ.reflection
  have hr : R v = e := Submodule.reflection_sub (hv.trans he.symm)
  have hm : MeasurableSet (ball d) := measurableSet_ball
  have heq : (∫ z in ball d, |⟪z, e⟫|) = beta d := by
    simp [beta, e, hd, EuclideanSpace.inner_single_right]
  rw [← heq, ← integral_indicator hm, ← integral_indicator hm,
    ← R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding
      ((ball d).indicator (fun z => |⟪z, e⟫|))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [indicator, ball, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  rw [← hr, R.inner_map_map]

theorem avg_dot (hd : 0 < d) (v : Euc d) :
    (∫ z in ball d, |⟪z, v⟫|) = beta d * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have he := avg_unit hd _ hunit
  simp_rw [real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hn, integral_const_mul] at he
  rw [inv_mul_eq_div, div_eq_iff hn.ne'] at he
  exact he

theorem beta_pos (hd : 0 < d) : 0 < beta d := by
  let e : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  rw [← avg_unit hd e he]
  have hc : Continuous (fun z : Euc d => |⟪z, e⟫|) := by fun_prop
  rw [integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) (int_ball hc)]
  have ho : IsOpen (Function.support (fun z : Euc d => |⟪z, e⟫|)) :=
    isOpen_ne_fun hc continuous_const
  rw [Measure.restrict_apply ho.measurableSet]
  apply (ho.inter Metric.isOpen_ball).measure_pos volume
  refine ⟨(1 / 2 : ℝ) • e, ?_, ?_⟩
  · simp [Function.mem_support, real_inner_smul_left, he]
  · norm_num [Metric.mem_ball, norm_smul, he]

variable {s : Finset (Euc d)} {p : Euc d → Euc d → ℝ}

theorem Weights.reconstruct (hp : Weights s p) (a : Euc d → ℝ) :
    Test (fun x => ∑ i ∈ s, a i * p i x) :=
  Test.sum s fun i hi => (hp.test i hi).const_mul _

theorem Weights.reconstruct_moment (hp : Weights s p) (a : Euc d → ℝ) (U : Set (Euc d)) :
    moment U (fun x => ∑ i ∈ s, a i * p i x) = ∑ i ∈ s, a i • moment U (p i) := by
  rw [moment_sum U s (fun i hi => (hp.test i hi).const_mul (a i))]
  exact Finset.sum_congr rfl fun i hi => moment_const_mul U (hp.test i hi) _

theorem component_test {φ : Euc d → Euc d} (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (i : Fin d) : Test (fun y => φ y i) :=
  ⟨(EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp hc,
    hk.comp_left (g := fun y : Euc d => y i) rfl⟩

theorem integral_divField (U : Set (Euc d)) {φ : Euc d → Euc d}
    (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    (∫ x in U, divField φ x) = ∑ j : Fin d, moment U (fun y => φ y j) j :=
  integral_finsetSum _ (fun i _ => ((component_test hc hk i).pd_int i).integrableOn)

theorem Weights.integral_div (hp : Weights s p) (a : Euc d → Euc d) (U : Set (Euc d)) :
    (∫ x in U, divField (fun y => ∑ i ∈ s, p i y • a i) x) = ∑ i ∈ s, ⟪a i, moment U (p i)⟫ := by
  have hc : ContDiff ℝ 1 (fun y => ∑ i ∈ s, p i y • a i) :=
    ContDiff.sum fun i hi => (hp.test i hi).1.smul (contDiff_const (c := a i))
  have hk : HasCompactSupport (fun y => ∑ i ∈ s, p i y • a i) :=
    compact_sum s fun i hi => (hp.test i hi).2.smul_right (f' := fun _ => a i)
  rw [integral_divField U hc hk]
  simp_rw [dot_eq]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs (v : Euc d → Euc d) : (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j :=
    map_sum (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ) v s
  have hv (y) : (∑ i ∈ s, p i y • a i) j = ∑ i ∈ s, a i j * p i y := by
    rw [hs]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hv, hp.reconstruct_moment, hs]
  rfl

theorem Weights.vector_bound (hp : Weights s p) {a : Euc d → Euc d} (ha : ∀ i, ‖a i‖ ≤ 1)
    (x : Euc d) : ‖∑ i ∈ s, p i x • a i‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hp.total x))
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg i hi x)]
  exact mul_le_of_le_one_right (hp.nonneg i hi x) (ha i)

theorem Weights.sum_norm_le (hp : Weights s p) (hv : variation U < ⊤) :
    ∑ i ∈ s, ‖moment U (p i)‖ ≤ (variation U).toReal := by
  let a (i) := ‖moment U (p i)‖⁻¹ • moment U (p i)
  have ha (i) : ‖a i‖ ≤ 1 := by
    by_cases h0 : moment U (p i) = 0
    · simp [a, h0]
    simp [a, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hs (i) : ⟪a i, moment U (p i)⟫ = ‖moment U (p i)‖ := by
    by_cases h0 : moment U (p i) = 0
    · simp [h0]
    unfold a
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h0)]
  simp_rw [← hs]
  rw [← hp.integral_div a U]
  exact divField_le hv (ContDiff.sum fun i hi =>
    (hp.test i hi).1.smul (contDiff_const (c := a i)))
    (compact_sum s fun i hi => (hp.test i hi).2.smul_right (f' := fun _ => a i))
    (hp.vector_bound ha)

theorem Weights.error_bound (hp : Weights s p) (hv : variation U < ⊤)
    {f : Euc d → ℝ} (hf : Test f) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ x, |f x - ∑ i ∈ s, f i * p i x| ≤ δ) :
    ‖moment U f - ∑ i ∈ s, f i • moment U (p i)‖ ≤ δ * (variation U).toReal := by
  rw [← hp.reconstruct_moment f U, ← moment_sub U hf (hp.reconstruct f)]
  exact moment_bound hv (hf.sub (hp.reconstruct f)) hδ he

/-- An upper bound valid on all finite smooth partitions also bounds the
distributional perimeter. -/
theorem variation_le_of_weights (hv : variation U < ⊤) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s p, Weights s p → ∑ i ∈ s, ‖moment U (p i)‖ ≤ C) :
    (variation U).toReal ≤ C := by
  suffices hsup : variation U ≤ ENNReal.ofReal C by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq (ENNReal.toReal_ofReal hC)
  refine iSup_le fun ⟨φ, hc, hk, hb⟩ => ENNReal.ofReal_le_of_le_toReal ?_
  rw [ENNReal.toReal_ofReal hC]
  change (∫ x in U, divField φ x) ≤ C
  have hcomp := component_test hc hk
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := ((h0.mul_const (variation U).toReal).const_mul (d : ℝ)).add_const C
  rw [zero_mul, mul_zero, zero_add] at hlim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s, p, hp, he⟩ := approximate_family hcomp hδ
  let ψ (x : Euc d) := ∑ i ∈ s, p i x • φ i
  have hc' : ContDiff ℝ 1 ψ :=
    ContDiff.sum fun i hi => (hp.test i hi).1.smul (contDiff_const (c := φ i))
  have hk' : HasCompactSupport ψ :=
    compact_sum s fun i hi => (hp.test i hi).2.smul_right (f' := fun _ => φ i)
  have hψ : (∫ x in U, divField ψ x) ≤ C := by
    unfold ψ
    rw [hp.integral_div]
    refine (Finset.sum_le_sum fun i _ => ?_).trans (h s p hp)
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb i)))
  have hdif (j : Fin d) :
      moment U (fun y => φ y j) j - moment U (fun y => ψ y j) j ≤ δ * (variation U).toReal := by
    have hrec : (fun y => ψ y j) = fun y => ∑ i ∈ s, φ i j * p i y := by
      funext y
      have hs : ψ y j = ∑ i ∈ s, (p i y • φ i) j :=
        map_sum (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ) (fun i => p i y • φ i) s
      rw [hs]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have ha := hp.error_bound hv (hcomp j) hδ (he j)
    rw [hrec, hp.reconstruct_moment]
    exact (le_abs_self _).trans ((PiLp.norm_apply_le _ j).trans ha)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hdif j)
  rw [Finset.sum_sub_distrib, ← integral_divField U hc hk, ← integral_divField U hc' hk',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (sub_le_iff_le_add.mp hsum).trans (add_le_add le_rfl hψ)

end Fixed
end Drum
end
