-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib
public import Drum.Proofs.ProfileDefs
public import Drum.Proofs.LocalRanksFlat
public import Drum.Proofs.FixedGap
public import Drum.Proofs.FixedScale

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Convolution
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false

namespace Profile
open Moving Fixed

/-! A2. Smooth recovery before coarea.

We choose the translation step after fixing the smoothing radius.
Uniform continuity of the kernel derivative gives a Taylor remainder
with an arbitrarily small coefficient. Subtracting the constant
translate makes its integral proportional to the averaged shift gap. -/

variable {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ} {l : ℝ}

private theorem a2_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (F : α → β → ℝ) (g : α → ℝ)
    (hm : Measurable (Function.uncurry F)) (hn : ∀ a b, 0 ≤ F a b)
    (hi : ∀ a, Integrable (F a) ν) (hg : Integrable g μ)
    (he : ∀ a, (∫ b, F a b ∂ν) = g a) :
    Integrable (fun b => ∫ a, F a b ∂μ) ν ∧
      (∫ b, ∫ a, F a b ∂μ ∂ν) = ∫ a, g a ∂μ := by
  have H : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hi, hg.congr (ae_of_all _ fun a => ?_)⟩
    rw [← he a]
    exact integral_congr_ae (ae_of_all _ fun b => (Real.norm_of_nonneg (hn a b)).symm)
  refine ⟨H.integral_prod_right, (integral_integral_swap H).symm.trans ?_⟩
  exact integral_congr_ae (ae_of_all _ he)

private theorem a2_ind_int (hU : IsFiniteVolOpen U) : Integrable (ind U) :=
  (integrable_indicator_iff hU.1.measurableSet).mpr (integrableOn_const hU.2.2.ne)

private theorem a2_ind_meas (hU : IsFiniteVolOpen U) : Measurable (ind U) :=
  measurable_const.indicator hU.1.measurableSet

private theorem a2_sub_int (hv : Integrable v) (q : Euc d) :
    Integrable (fun x => v (x - q)) := by
  simpa only [sub_eq_add_neg] using hv.comp_add_right (-q)

private theorem a2_gap (hU : IsFiniteVolOpen U) (q : Euc d) :
    (∫ x, |ind U (x-q) - ind U x|) = shiftGap U q := by
  let S := (U \ translateSet U q) ∪ (translateSet U q \ U)
  have hm := (translate_open hU.1 q).measurableSet
  have hs : MeasurableSet S :=
    (hU.1.measurableSet.diff hm).union (hm.diff hU.1.measurableSet)
  have he : (fun x => |ind U (x-q) - ind U x|) =
      S.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ U <;> by_cases hy : x-q ∈ U <;>
      simp [ind, S, translateSet, hx, hy]
  rw [he, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rfl

private theorem a2_forward (hU : IsFiniteVolOpen U) (q : Euc d) :
    (∫ x, |ind U (x+q) - ind U x|) = shiftGap U q := by
  rw [← a2_gap hU q, ← integral_add_right_eq_self
    (fun x => |ind U (x-q) - ind U x|) q]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [add_sub_cancel_right, abs_sub_comm])

private theorem a2_gap_int (hU : IsFiniteVolOpen U) (l : ℝ) :
    IntegrableOn (fun z => shiftGap U (l • z)) (ball d) := by
  have hm : Measurable (fun z => shiftGap U (l • z)) :=
    (measurable_shiftGap hU.1).comp (by fun_prop)
  refine (integrableOn_const (C := 2 * vol U) (LocalRanks.unit_fin d)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ shiftGap U (l • z) from ENNReal.toReal_nonneg)]
  exact LocalRanks.gap_le hU _

private theorem a2_normalization (hd : 0 < d) (U : Set (Euc d)) (hl : 0 < l) :
    (∫ z in ball d, shiftGap U (l • z)) = translation U l * (l * beta d) := by
  change _ = ((∫ z in ball d, shiftGap U (l • z)) / (l * beta d)) * _
  rw [div_mul_cancel₀ _ (mul_pos hl (beta_pos hd)).ne']

private theorem a2_grad_cont (hv : ContDiff ℝ 1 v) : Continuous (grad v) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
    (hv.continuous_fderiv one_ne_zero)

private theorem a2_dot (v : Euc d → ℝ) (x z : Euc d) :
    ⟪z, grad v x⟫ = fderiv ℝ v x z := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

private theorem a2_line (hv : ContDiff ℝ 1 v) (x z : Euc d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v (x + s • z)) ⟪z, grad v (x + t • z)⟫ t := by
  have hp : HasDerivAt (fun s : ℝ => x + s • z) z t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_add x
  rw [a2_dot]
  exact ((hv.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hp

private def a2_direction (v : Euc d → ℝ) (z : Euc d) :=
  ∫ x, |⟪z, grad v x⟫|

/-- The normalization is the very same first moment used by `translation`. -/
private theorem a2_average (hd : 0 < d) (hv : Trial v) :
    IntegrableOn (a2_direction v) (ball d) ∧
      (∫ z in ball d, a2_direction v z) = beta d * perimeter v := by
  have hc := a2_grad_cont hv.smooth
  obtain ⟨hi, he⟩ := a2_swap volume (volume.restrict (ball d))
    (fun x z : Euc d => |⟪z, grad v x⟫|) (fun x => beta d * ‖grad v x‖)
    (by unfold Function.uncurry; fun_prop) (fun _ _ => abs_nonneg _)
    (fun x => int_ball (by fun_prop)) (hv.grad_int.norm.const_mul _)
    (fun x => avg_dot hd (grad v x))
  rw [integral_const_mul] at he
  exact ⟨hi, he⟩

private theorem a2_segment (hv : Trial v) (z : Euc d) :
    (∫ x, |v (x+z) - v x|) ≤ a2_direction v z := by
  have hc := a2_grad_cont hv.smooth
  let D (x : Euc d) := |⟪z, grad v x⟫|
  have hi : Integrable D := by
    refine (hv.grad_int.norm.const_mul ‖z‖).mono'
      (Continuous.aestronglyMeasurable (by unfold D; fun_prop)) (ae_of_all _ fun x => ?_)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_real_inner_le_norm _ _
  obtain ⟨hj, he⟩ := a2_swap (volume.restrict (Ioc (0 : ℝ) 1)) volume
    (fun t x => D (x + t • z)) (fun _ => a2_direction v z)
    (by unfold Function.uncurry D; fun_prop) (fun _ _ => abs_nonneg _)
    (fun t => hi.comp_add_right _) (integrableOn_const (by simp))
    (fun t => integral_add_right_eq_self D (t • z))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul] at he
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hj ?_).trans_eq he
  refine ae_of_all _ fun x => ?_
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => a2_line hv.smooth x z t)
    ((show Continuous (fun t : ℝ => ⟪z, grad v (x+t • z)⟫) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero] at h
  dsimp only
  rw [← h]
  exact abs_integral_le_integral_abs

/-- A2 lower bound at the fixed comparison radius one. -/
theorem recovery_lower_bound (hd : 0 < d) (hU : IsFiniteVolOpen U) (hv : Trial v) :
    sizeAtOne U - (2 * vol (ball d) / beta d) * (∫ x, |v x - ind U x|) ≤
      perimeter v := by
  let E (x) := |v x - ind U x|
  have hi : Integrable E := (hv.int.sub (a2_ind_int hU)).abs
  have h (z : Euc d) : shiftGap U z ≤ a2_direction v z + 2 * ∫ x, E x := by
    have hj : Integrable (fun x => |v (x+z) - v x|) :=
      ((hv.int.comp_add_right z).sub hv.int).abs
    have H : (∫ x, |ind U (x+z) - ind U x|) ≤
        ∫ x, |v (x+z) - v x| + E (x+z) + E x := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((hj.add (hi.comp_add_right z)).add hi) (ae_of_all _ fun x => ?_)
      have h₁ := abs_sub_le (ind U (x+z)) (v (x+z)) (ind U x)
      rw [abs_sub_comm (ind U (x+z)) (v (x+z))] at h₁
      dsimp only [E]
      linarith only [h₁, abs_sub_le (v (x+z)) (v x) (ind U x)]
    have hsum : Integrable (fun x => |v (x+z) - v x| + E (x+z)) :=
      hj.add (hi.comp_add_right z)
    rw [a2_forward hU, integral_add hsum hi,
      integral_add hj (hi.comp_add_right z), integral_add_right_eq_self E z] at H
    linarith only [H, a2_segment hv z]
  obtain ⟨hp, he⟩ := a2_average hd hv
  have hc : IntegrableOn (fun _ : Euc d => 2 * ∫ x, E x) (ball d) :=
    integrableOn_const (LocalRanks.unit_fin d)
  have H : (∫ z in ball d, shiftGap U ((1 : ℝ) • z)) ≤
      ∫ z in ball d, a2_direction v z + 2 * ∫ x, E x :=
    integral_mono (a2_gap_int hU 1) (hp.add hc) (fun z => by simpa using h z)
  rw [a2_normalization hd U one_pos, one_mul, integral_add hp hc, he,
    setIntegral_const, smul_eq_mul] at H
  change sizeAtOne U * beta d ≤ beta d * perimeter v + vol (ball d) * (2 * ∫ x, E x) at H
  have hb := beta_pos hd
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sub, ← mul_assoc, show beta d * (2 * vol (ball d) / beta d) =
    2 * vol (ball d) by field_simp]
  change beta d * sizeAtOne U - 2 * vol (ball d) * (∫ x, E x) ≤ _
  linarith only [H]

private structure A2Kernel (d : ℕ) where
  w : Euc d → ℝ
  ht : Test w
  nn : ∀ y, 0 ≤ w y
  mass : (∫ y, w y) = 1
  off : ∀ y, 1 / 2 ≤ ‖y‖ → w y = 0

private theorem a2_kernel (d : ℕ) : Nonempty (A2Kernel d) := by
  let b : ContDiffBump (0 : Euc d) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have ht : Test (b : Euc d → ℝ) := ⟨b.contDiff, b.hasCompactSupport⟩
  have h₀ : b 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
  have hm : 0 < ∫ y, b y :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      b.hasCompactSupport (fun _ => b.nonneg) (h₀.trans_ne one_ne_zero)
  refine ⟨⟨_, ht.const_mul (∫ y, b y)⁻¹,
    fun _ => mul_nonneg (inv_pos.mpr hm).le b.nonneg, ?_, ?_⟩⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  · intro y hy
    rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact hy), mul_zero]

private def a2_diff (U : Set (Euc d)) (l : ℝ) (x y : Euc d) :=
  ind U (x-l • y) - ind U x

private def a2_osc (U : Set (Euc d)) (l : ℝ) (x : Euc d) :=
  ∫ y in ball d, |a2_diff U l x y|

private theorem a2_osc_int (hd : 0 < d) (hU : IsFiniteVolOpen U) (hl : 0 < l) :
    Integrable (a2_osc U l) ∧
      (∫ x, a2_osc U l x) = translation U l * (l * beta d) := by
  have hm := a2_ind_meas hU
  have hi := a2_ind_int hU
  obtain ⟨hj, he⟩ := a2_swap (volume.restrict (ball d)) volume
    (fun y x => |a2_diff U l x y|) (fun y => shiftGap U (l • y))
    (by unfold Function.uncurry a2_diff; fun_prop) (fun _ _ => abs_nonneg _)
    (fun y => ((a2_sub_int hi (l • y)).sub hi).abs)
    (a2_gap_int hU l) (fun y => a2_gap hU (l • y))
  exact ⟨hj, he.trans (a2_normalization hd U hl)⟩

private theorem a2_weight (hU : IsFiniteVolOpen U) (l : ℝ) (x : Euc d)
    {μ : Measure (Euc d)} {f : Euc d → ℝ} (hi : Integrable f μ) :
    Integrable (fun y => f y * ind U (x-l • y)) μ := by
  have hm := hU.1.measurableSet.preimage
    (show Measurable (fun y : Euc d => x-l • y) by fun_prop)
  refine (hi.indicator hm).congr (ae_of_all _ fun y => ?_)
  by_cases hy : x-l • y ∈ U <;> simp [ind, hy]

private theorem a2_diff_int (hU : IsFiniteVolOpen U) (l : ℝ) (x : Euc d)
    {f : Euc d → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => f y * a2_diff U l x y) (ball d) := by
  simp_rw [a2_diff, mul_sub]
  exact (a2_weight hU l x (int_ball hf)).sub ((int_ball hf).mul_const _)

private theorem a2_abs_int (hU : IsFiniteVolOpen U) (l : ℝ) (x : Euc d) :
    IntegrableOn (fun y => |a2_diff U l x y|) (ball d) := by
  simpa only [IntegrableOn, one_mul] using
    (a2_diff_int hU l x (f := fun _ => (1 : ℝ)) continuous_const).abs

private theorem a2_bound (hU : IsFiniteVolOpen U) (l : ℝ) (x : Euc d)
    (f : Euc d → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    |∫ y in ball d, f y * a2_diff U l x y| ≤ C * a2_osc U l x := by
  rw [a2_osc, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((a2_abs_int hU l x).const_mul C)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf y) (abs_nonneg _)

private def a2_moll (k : A2Kernel d) (U : Set (Euc d)) (l : ℝ) (x : Euc d) :=
  ∫ y, k.w y * ind U (x-l • y)

private theorem a2_smooth (k : A2Kernel d) (hU : IsFiniteVolOpen U) (hl : 0 < l) :
    ContDiff ℝ 1 (a2_moll k U l) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := a2_ind_int (isFiniteVolOpen_zoom hU hl)
  have hc : ContDiff ℝ 1 (convolution k.w (ind (zoom U l)) L volume) :=
    k.ht.2.contDiff_convolution_left _ k.ht.1 hi.locallyIntegrable
  have he : a2_moll k U l =
      (convolution k.w (ind (zoom U l)) L volume) ∘ (fun x => l⁻¹ • x) := by
    funext x
    change (∫ y, k.w y * ind U (x-l • y)) =
      ∫ y, k.w y * ind (zoom U l) (l⁻¹ • x-y)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [ind, Set.indicator, smul_sub, smul_inv_smul₀ hl.ne']
  rw [he]
  exact hc.comp (by fun_prop)

/-- The centering identity supplies cancellation for both derivatives and errors. -/
private theorem a2_center (k : A2Kernel d) (hU : IsFiniteVolOpen U) (l : ℝ) (x w : Euc d)
    (hw : ‖w‖ < 1/2) :
    a2_moll k U l (x+l • w) - ind U x =
      ∫ y in ball d, k.w (y+w) * a2_diff U l x y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hi := k.ht.int.comp_add_right w
    simp_rw [a2_diff, mul_sub]
    rw [integral_sub (a2_weight hU l x hi) (hi.mul_const _),
      integral_mul_const, integral_add_right_eq_self k.w w, k.mass, one_mul]
    unfold a2_moll
    rw [← integral_add_right_eq_self (fun y => k.w y * ind U (x+l • w-l • y)) w]
    have he (y : Euc d) : x+l • w-l • (y+w) = x-l • y := by
      rw [smul_add]
      abel
    simp_rw [he]
  · intro y hy
    have h₁ : 1 ≤ ‖y‖ := by simpa [ball, Metric.mem_ball] using hy
    have h₂ : ‖y‖ ≤ ‖y+w‖ + ‖w‖ := by
      simpa using norm_sub_le (y+w) w
    rw [k.off _ (by linarith), zero_mul]

private theorem a2_derivative (k : A2Kernel d) (hU : IsFiniteVolOpen U) (hl : 0 < l) (x z : Euc d) :
    l * ⟪z, grad (a2_moll k U l) x⟫ =
      ∫ y in ball d, fderiv ℝ k.w y z * a2_diff U l x y := by
  let F (t : ℝ) (y : Euc d) := k.w (y+t • z) * a2_diff U l x y
  let J (t : ℝ) (y : Euc d) := fderiv ℝ k.w (y+t • z) z * a2_diff U l x y
  have hc := k.ht.1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (k.ht.2.fderiv ℝ).exists_bound_of_continuous hc
  have hi (t) : IntegrableOn (F t) (ball d) :=
    a2_diff_int hU l x (k.ht.1.continuous.comp (continuous_id.add continuous_const))
  have hj (t) : IntegrableOn (J t) (ball d) :=
    a2_diff_int hU l x ((hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const)
  have hb (y : Euc d) (t : ℝ) : ‖J t y‖ ≤ C * ‖z‖ * |a2_diff U l x y| := by
    dsimp only [J]
    rw [norm_mul, Real.norm_eq_abs (a2_diff U l x y)]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ k.w (y+t • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (abs_nonneg _)
  have hd (y : Euc d) (t : ℝ) : HasDerivAt (fun s => F s y) (J t y) t := by
    have hp : HasDerivAt (fun s : ℝ => y+s • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add y
    exact ((k.ht.diff _).hasFDerivAt.comp_hasDerivAt t hp).mul_const _
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := J) (bound := fun y => C * ‖z‖ * |a2_diff U l x y|)
    (x₀ := (0 : ℝ)) (s := univ) (μ := volume.restrict (ball d)) univ_mem
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0)
    (hj 0).aestronglyMeasurable (Eventually.of_forall fun y t _ => hb y t)
    ((a2_abs_int hU l x).const_mul _) (Eventually.of_forall fun y t _ => hd y t)).2
  have H' : HasDerivAt (fun t : ℝ => a2_moll k U l (x+t • (l • z)) - ind U x)
      (∫ y in ball d, J 0 y) 0 := by
    apply H.congr_of_eventuallyEq
    have ht : Continuous (fun t : ℝ => ‖t • z‖) := by fun_prop
    filter_upwards [(ht.tendsto 0).eventually
      (gt_mem_nhds (show ‖(0 : ℝ) • z‖ < 1/2 by norm_num))] with t ht'
    rw [smul_comm t l z]
    exact a2_center k hU l x _ ht'
  have he := ((a2_line (a2_smooth k hU hl) x (l • z) 0).sub_const (ind U x)).unique H'
  simpa only [J, zero_smul, add_zero, real_inner_smul_left] using he

private theorem a2_trial (k : A2Kernel d) (hd : 0 < d) (hU : IsFiniteVolOpen U) (hl : 0 < l)
    {C : ℝ} (hC : ∀ y, |k.w y| ≤ C) :
    Trial (a2_moll k U l) ∧
      (∫ x, |a2_moll k U l x - ind U x|) ≤ C * (translation U l * (l * beta d)) := by
  obtain ⟨ha, he⟩ := a2_osc_int hd hU hl
  have hc := a2_smooth k hU hl
  have hb (x) : |a2_moll k U l x - ind U x| ≤ C * a2_osc U l x := by
    have h := a2_center k hU l x 0 (by norm_num)
    simp only [smul_zero, add_zero] at h
    rw [h]
    exact a2_bound hU l x k.w C hC
  have hi : Integrable (a2_moll k U l - ind U) :=
    (ha.const_mul C).mono'
      (hc.continuous.aestronglyMeasurable.sub (a2_ind_int hU).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Pi.sub_apply, Real.norm_eq_abs]; exact hb x)
  refine ⟨⟨hc, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    constructor
    · exact integral_nonneg fun y => mul_nonneg (k.nn y)
        (by by_cases h : x-l • y ∈ U <;> simp [ind, h])
    · exact (integral_mono (a2_weight hU l x k.ht.int) k.ht.int
        (fun y => mul_le_of_le_one_right (k.nn y)
          (by by_cases h : x-l • y ∈ U <;> simp [ind, h]))).trans_eq k.mass
  · simpa only [sub_add_cancel] using hi.add (a2_ind_int hU)
  · obtain ⟨D, hD⟩ := (k.ht.2.fderiv ℝ).exists_bound_of_continuous
      (k.ht.1.continuous_fderiv one_ne_zero)
    have hD₀ := (norm_nonneg _).trans (hD 0)
    refine (ha.const_mul (D/l)).mono' (a2_grad_cont hc).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [grad, LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (div_nonneg hD₀ hl.le) (integral_nonneg fun _ => abs_nonneg _))
    intro z
    have H := a2_bound hU l x (fun y => fderiv ℝ k.w y z) (D * ‖z‖)
      (fun y => by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ k.w y).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _)))
    rw [← a2_derivative k hU hl x z, abs_mul, abs_of_pos hl, a2_dot] at H
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ hl
    exact H.trans_eq (by unfold a2_osc; field_simp <;> ring)
  · rw [← he, ← integral_const_mul]
    exact integral_mono hi.abs (ha.const_mul C) hb

private theorem a2_contraction (k : A2Kernel d) (hU : IsFiniteVolOpen U) (l : ℝ) (q : Euc d) :
    (∫ x, |a2_moll k U l (x+q) - a2_moll k U l x|) ≤ shiftGap U q := by
  let J (x) := |ind U (x+q) - ind U x|
  have hu := a2_ind_int hU
  have hi : Integrable J := ((hu.comp_add_right q).sub hu).abs
  have hm : Measurable J := by
    have h := a2_ind_meas hU
    unfold J
    fun_prop
  have hk := k.ht.1.continuous.measurable
  obtain ⟨ha, he⟩ := a2_swap volume volume
    (fun y x => k.w y * J (x-l • y)) (fun y => k.w y * shiftGap U q)
    (by unfold Function.uncurry; fun_prop) (fun y _ => mul_nonneg (k.nn y) (abs_nonneg _))
    (fun y => (a2_sub_int hi (l • y)).const_mul _) (k.ht.int.mul_const _)
    (fun y => by
      rw [integral_const_mul, integral_sub_right_eq_self J (l • y)]
      exact congrArg (k.w y * ·) (a2_forward hU q))
  rw [integral_mul_const, k.mass, one_mul] at he
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ha ?_).trans_eq he
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [a2_moll, a2_moll, ← integral_sub (a2_weight hU l (x+q) k.ht.int)
    (a2_weight hU l x k.ht.int)]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only [J]
  rw [← mul_sub, abs_mul, abs_of_nonneg (k.nn y),
    show x+q-l • y = x-l • y+q by abel]

/-- Uniform first order approximation of the fixed kernel in every unit direction. -/
private theorem a2_taylor (k : A2Kernel d) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ z ∈ ball d, ∀ y : Euc d,
      |k.w (y+r • z) - k.w y - r * fderiv ℝ k.w y z| ≤ r*l := by
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.mp
    ((k.ht.2.fderiv ℝ).uniformContinuous_of_continuous
      (k.ht.1.continuous_fderiv one_ne_zero)) l hl
  let r := min (δ/2) (1/4)
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨r, hr, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro z hz y
  have hz' : ‖z‖ ≤ 1 := by
    exact (show ‖z‖ < 1 by simpa [ball, Metric.mem_ball] using hz).le
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => k.w (y+s • z))
      (fderiv ℝ k.w (y+t • z) z) t := by
    have hp : HasDerivAt (fun s : ℝ => y+s • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add y
    exact (k.ht.diff _).hasFDerivAt.comp_hasDerivAt t hp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (k.ht.1.continuous.comp (show Continuous (fun s : ℝ => y+s • z) by fun_prop)).continuousOn
    (fun t _ => hd t)
  simp only [Function.comp_apply, zero_smul, add_zero, sub_zero] at he
  have hdist : dist (y+t • z) y < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right ht.1.le hz').trans_lt (ht.2.trans hrδ)
  have hD := H hdist
  rw [dist_eq_norm] at hD
  have hB := ((fderiv ℝ k.w (y+t • z) - fderiv ℝ k.w y).le_opNorm z).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hz').trans hD.le)
  rw [← (eq_div_iff hr.ne').mp he, mul_comm _ r, ← mul_sub, abs_mul, abs_of_pos hr]
  rw [Real.norm_eq_abs] at hB
  exact mul_le_mul_of_nonneg_left hB hr.le

private theorem a2_upper (k : A2Kernel d) (hd : 0 < d) (hU : IsFiniteVolOpen U) (hl : 0 < l)
    (hv : Trial (a2_moll k U l)) {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (ht : ∀ z ∈ ball d, ∀ y : Euc d,
      |k.w (y+r • z) - k.w y - r * fderiv ℝ k.w y z| ≤ r*l) :
    perimeter (a2_moll k U l) ≤ translation U (l*r) + vol (ball d) * l * translation U l := by
  let v := a2_moll k U l
  obtain ⟨ha, he⟩ := a2_osc_int hd hU hl
  have hstep (z : Euc d) (hz : z ∈ ball d) (x : Euc d) :
      (l*r) * |⟪z, grad v x⟫| ≤
        |v (x+(l*r) • z) - v x| + (r*l) * a2_osc U l x := by
    have hz' : ‖z‖ ≤ 1 :=
      (show ‖z‖ < 1 by simpa [ball, Metric.mem_ball] using hz).le
    have hw : ‖r • z‖ < 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hz').trans_lt hr'
    have h₁ := a2_diff_int hU l x
      (f := fun y => k.w (y+r • z)) (k.ht.1.continuous.comp (continuous_id.add continuous_const))
    have h₂ := a2_diff_int hU l x k.ht.1.continuous
    have h₃ := a2_diff_int hU l x (f := fun y => fderiv ℝ k.w y z)
      ((k.ht.1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have H := a2_bound hU l x
      (fun y => k.w (y+r • z) - k.w y - r * fderiv ℝ k.w y z) (r*l) (ht z hz)
    have h₀ := a2_center k hU l x 0 (by norm_num)
    simp only [smul_zero, add_zero] at h₀
    simp only [sub_mul, mul_assoc r] at H
    have hdiff : IntegrableOn (fun y => k.w (y+r • z) * a2_diff U l x y -
        k.w y * a2_diff U l x y) (ball d) := h₁.sub h₂
    rw [integral_sub hdiff (h₃.const_mul r), integral_sub h₁ h₂,
      integral_const_mul, ← a2_derivative k hU hl x z, ← a2_center k hU l x _ hw,
      ← h₀, smul_smul, show ∀ a b c : ℝ, a-c-(b-c) = a-b by intros; ring,
      ← mul_assoc r l, mul_comm r l, abs_sub_comm] at H
    have H' := (abs_sub_abs_le_abs_sub _ _).trans H
    rw [abs_mul, abs_of_pos (mul_pos hl hr)] at H'
    unfold v
    linarith only [H']
  let B := (r*l) * (translation U l * (l * beta d))
  have hdir (z : Euc d) (hz : z ∈ ball d) :
      (l*r) * a2_direction v z ≤ shiftGap U ((l*r) • z) + B := by
    have hi : Integrable (fun x => |v (x+(l*r) • z) - v x|) :=
      ((hv.int.comp_add_right _).sub hv.int).abs
    have H : (∫ x, (l*r) * |⟪z, grad v x⟫|) ≤
        ∫ x, |v (x+(l*r) • z) - v x| + (r*l) * a2_osc U l x :=
      integral_mono_of_nonneg (ae_of_all _ fun _ =>
        mul_nonneg (mul_pos hl hr).le (abs_nonneg _))
        (hi.add (ha.const_mul _)) (ae_of_all _ (hstep z hz))
    rw [integral_const_mul, integral_add hi (ha.const_mul _), integral_const_mul, he] at H
    exact H.trans (add_le_add (a2_contraction k hU l _) le_rfl)
  obtain ⟨hp, hp'⟩ := a2_average hd hv
  have hc : IntegrableOn (fun _ : Euc d => B) (ball d) :=
    integrableOn_const (LocalRanks.unit_fin d)
  have hg := a2_gap_int hU (l*r)
  have H : (∫ z in ball d, (l*r) * a2_direction (a2_moll k U l) z) ≤
      ∫ z in ball d, shiftGap U ((l*r) • z) + B :=
    setIntegral_mono_on (hp.const_mul _) (hg.add hc) measurableSet_ball hdir
  rw [integral_const_mul, hp', integral_add hg hc,
    a2_normalization hd U (mul_pos hl hr), setIntegral_const, smul_eq_mul] at H
  change (l*r) * (beta d * perimeter (a2_moll k U l)) ≤
    translation U (l*r) * (l*r * beta d) + vol (ball d) * B at H
  unfold B at H
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hl hr) (beta_pos hd))
  linarith only [H]

/-- Uniform quantitative recovery for one domain. The smaller translation
radius depends only on the smoothing radius and dimension. -/
theorem recovery_estimates (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l → ∃ r : ℝ, 0 < r ∧
      ∀ U : Set (Euc d), IsFiniteVolOpen U → ∃ v : Euc d → ℝ, Trial v ∧
        (∫ x, |v x - ind U x|) ≤ C * l * translation U l ∧
        perimeter v ≤ translation U r + vol (ball d) * l * translation U l := by
  obtain ⟨k⟩ := a2_kernel d
  obtain ⟨C, hC⟩ := k.ht.2.exists_bound_of_continuous k.ht.1.continuous
  have hC' (y) : |k.w y| ≤ C := by simpa only [Real.norm_eq_abs] using hC y
  refine ⟨C * beta d, mul_nonneg ((norm_nonneg _).trans (hC 0)) (beta_pos hd).le, ?_⟩
  intro l hl
  obtain ⟨r, hr, hr', ht⟩ := a2_taylor k hl
  refine ⟨l*r, mul_pos hl hr, ?_⟩
  intro U hU
  obtain ⟨hv, he⟩ := a2_trial k hd hU hl hC'
  exact ⟨_, hv, he.trans_eq (by ring), a2_upper k hd hU hl hv hr hr' ht⟩

/-- A2. Diagonal choice of the two fixed radii, followed by the sharp
lower bound at radius one. No regularity of the original boundary is used. -/
theorem recovery_proof {d : ℕ} (hd : 2 ≤ d) : Recovery d := by
  intro U hU hf
  have hd' : 0 < d := by omega
  obtain ⟨C, hC, H⟩ := recovery_estimates hd'
  let s (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hs (n) : 0 < s n := by unfold s; positivity
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r hr h using fun n => H (s n) (hs n)
  choose w hw he hp using fun n i => h n (U i) (hU i)
  let V := vol (ball d)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let E (n i : ℕ) := ∫ x, |w n i x - ind (U i) x|
  have hb (n : ℕ) : ∀ᶠ i in atTop,
      E n i / scale U i ≤ 2*C*s n ∧
      perimeter (w n i) / scale U i ≤ 1 + (1+2*V)*s n := by
    filter_upwards [scale_pos hf,
      (hf _ (hs n)).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      (hf _ (hr n)).eventually (gt_mem_nhds (lt_add_of_pos_right 1 (hs n)))]
      with i hi hl ht
    have ha := (div_lt_iff₀ hi).mp hl
    have hc := (div_lt_iff₀ hi).mp ht
    constructor
    · apply (div_le_iff₀ hi).mpr
      exact (he n i).trans (by
        linarith only [mul_le_mul_of_nonneg_left ha.le (mul_nonneg hC (hs n).le)])
    · apply (div_le_iff₀ hi).mpr
      refine (hp n i).trans ?_
      change translation (U i) (r n) + V * s n * translation (U i) (s n) ≤ _
      linarith only [hc, mul_le_mul_of_nonneg_left ha.le (mul_nonneg hV (hs n).le)]
  choose N hN using fun n => eventually_atTop.mp (hb n)
  let j (i : ℕ) := Nat.findGreatest (fun n => N n ≤ i) i
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (N n)] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  have ht := hs₀.comp hj
  have hdiag : ∀ᶠ i in atTop,
      E (j i) i / scale U i ≤ 2*C*s (j i) ∧
      perimeter (w (j i) i) / scale U i ≤ 1 + (1+2*V)*s (j i) := by
    filter_upwards [eventually_ge_atTop (N 0)] with i hi
    exact hN (j i) i (Nat.findGreatest_spec (P := fun n => N n ≤ i) (Nat.zero_le i) hi)
  have hE : Tendsto (fun i => E (j i) i / scale U i) atTop (𝓝 0) := by
    have hu := ht.const_mul (2*C)
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [scale_pos hf] with i hi
      exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) hi.le
    · exact hdiag.mono fun _ h => h.1
  refine ⟨fun i => w (j i) i, fun i => hw _ _, hE, ?_⟩
  have hu := (ht.const_mul (1+2*V)).const_add 1
  rw [mul_zero, add_zero] at hu
  have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hE.const_mul (2 * vol (ball d) / beta d))
  rw [mul_zero, sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu ?_ ?_
  · filter_upwards [scale_pos hf] with i hi
    have hlow := div_le_div_of_nonneg_right
      (recovery_lower_bound hd' (hU i) (hw (j i) i)) hi.le
    rw [sub_div, show sizeAtOne (U i) = scale U i from rfl,
      div_self hi.ne', mul_div_assoc] at hlow
    exact hlow
  · exact hdiag.mono fun _ h => h.2

end Profile
end Drum
end
