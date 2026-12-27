-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialBessel
public import Drum.Proofs.AxialNormalize
public import Drum.Proofs.AxialPartial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

/-- Symbols below use frequencies in cycles. -/
def rad (p : Euc d) : Euc d := (2*π) • p
def hemi (p : Euc d) := √(1-‖rad p‖^2)
def low (p : Euc d) := √(hemi p)
def excess (p : Euc d) := √(‖rad p‖^2-1)
def high (p : Euc d) := √(excess p)

def inK (U : Set (Euc d)) (q p : Euc d) : ℂ :=
  (((hemi q-hemi p) / low p : ℝ) : ℂ) * ceP U (q-p)
def outK (U : Set (Euc d)) (q p : Euc d) : ℂ :=
  ((hemi q / high p : ℝ) : ℂ) * ceP U (q-p)
def planeK (U : Set (Euc d)) (q p : Euc d) : ℂ :=
  (low p : ℂ) * ceP U (q-p)

theorem ceP_cont (ho : IsOpen U) (hb : Bornology.IsBounded U) : Continuous (ceP U) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc d)) Real.continuous_fourierChar
    continuous_inner (ind_int ho hb)

theorem diff_in (z p : Euc d) :
    ((hemi (z+p)-hemi p) / low p)^2 =
    {u : Euc d | ‖u‖ < 1}.indicator (diff (rad z)) (rad p) := by
  have he : rad (z+p) = rad p + rad z := by simp [rad,smul_add,add_comm]
  by_cases h : ‖rad p‖ < 1
  · have hi : 0 < 1-‖rad p‖^2 := by nlinarith [norm_nonneg (rad p)]
    rw [indicator_of_mem (by exact h),div_pow,low,Real.sq_sqrt (by unfold hemi; positivity)]
    unfold hemi diff radial
    rw [he,abs_of_pos hi,div_eq_mul_inv]
  · have ho : 1-‖rad p‖^2 ≤ 0 := by nlinarith
    rw [indicator_of_notMem (by exact h)]
    simp [low,hemi,Real.sqrt_eq_zero_of_nonpos ho]

theorem diff_out (z p : Euc d) :
    (hemi (z+p) / high p)^2 =
    {u : Euc d | 1 < ‖u‖}.indicator (diff (rad z)) (rad p) := by
  have he : rad (z+p) = rad p + rad z := by simp [rad,smul_add,add_comm]
  by_cases h : 1 < ‖rad p‖
  · have hi : 1-‖rad p‖^2 < 0 := by nlinarith
    rw [indicator_of_mem (by exact h),div_pow,high,Real.sq_sqrt (by unfold excess; positivity)]
    unfold hemi excess diff radial
    rw [he,abs_of_neg hi,neg_sub,Real.sqrt_eq_zero_of_nonpos hi.le,sub_zero,div_eq_mul_inv]
  · have ho : ‖rad p‖^2 - 1 ≤ 0 := by nlinarith [norm_nonneg (rad p)]
    rw [indicator_of_notMem (by exact h)]
    simp [high,excess,Real.sqrt_eq_zero_of_nonpos ho]

def shear (d : ℕ) : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) where
  toFun x := (x.1+x.2,x.2)
  invFun x := (x.1-x.2,x.2)
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := by change Measurable (fun x : Euc d × Euc d => (x.1+x.2,x.2));fun_prop
  measurable_invFun := by change Measurable (fun x : Euc d × Euc d => (x.1-x.2,x.2));fun_prop

theorem shear_mp (d : ℕ) :
    MeasurePreserving (shear d) (volume.prod volume) (volume.prod volume) :=
  by
    have hs : MeasurePreserving (Prod.swap : Euc d × Euc d → Euc d × Euc d)
        (volume.prod volume) (volume.prod volume) := ⟨measurable_swap, Measure.prod_swap⟩
    exact hs.comp ((measurePreserving_prod_add_right volume volume).comp hs)

theorem integral_kernel {k : Euc d → Euc d → ℂ} {g : Euc d → ℝ}
    (hm : Measurable (Function.uncurry k))
    (hi : ∀ z, Integrable (fun p => ‖k (z+p) p‖^2))
    (hg : Integrable g)
    (he : ∀ z, (∫ p, ‖k (z+p) p‖^2) = g z) :
    squareK k ∧ massK k = ∫ z, g z := by
  let f (x : Euc d × Euc d) := ‖k x.1 x.2‖^2
  have hf : Measurable f := hm.norm.pow_const _
  have hfi : Integrable (f ∘ shear d) (volume.prod volume) := by
    rw [integrable_prod_iff ((hf.comp (shear d).measurable).aestronglyMeasurable)]
    refine ⟨ae_of_all _ hi,hg.congr (ae_of_all _ fun z => ?_)⟩
    change g z = ∫ p, ‖‖k (z+p) p‖^2‖
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (he z).symm
  have hc := ((shear_mp d).integrable_comp hf.aestronglyMeasurable).mp hfi
  refine ⟨⟨hm,hc⟩,?_⟩
  unfold massK
  change (∫ x, f x ∂volume.prod volume) = _
  rw [← (shear_mp d).integral_comp (shear d).measurableEmbedding f,
    integral_prod (fun x => f (shear d x)) hfi]
  exact integral_congr_ae (ae_of_all _ he)

theorem diff_int (hd : 1 ≤ d) (z : Euc d) : Integrable (diff z) := by
  refine (major_int hd z).1.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold diff radial; fun_prop
  · exact ae_of_all _ fun p => by rw [Real.norm_of_nonneg (diff_nn _ _)]; exact majorizes _ _

theorem compute_kernel (hd : 1 ≤ d) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {k : Euc d → Euc d → ℂ} (hm : Measurable (Function.uncurry k))
    (A : Set (Euc d)) (hA : MeasurableSet A)
    (hk : ∀ z p, ‖k (z+p) p‖^2 = A.indicator (diff (rad z)) (rad p) * ‖ceP U z‖^2) :
    squareK k ∧ massK k = costI U (fun z => ceI z A) := by
  unfold costI
  rw [← integral_div]
  refine integral_kernel hm ?_ ((costI_int hd ho hb A).div_const _) ?_
  · intro z
    simp_rw [hk]
    exact (((diff_int hd _).indicator hA).comp_smul
      (show (2:ℝ)*π ≠ 0 by positivity)).mul_const _
  · intro z
    simp_rw [hk]
    unfold rad
    rw [integral_mul_const,Measure.integral_comp_smul volume
      (A.indicator (diff ((2*π) • z))) (2*π),finrank_euclideanSpace_fin,smul_eq_mul,
      abs_of_pos (by positivity),integral_indicator hA,ceI_eq]
    ring

theorem in_cost (hd : 1 ≤ d) (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    squareK (inK U) ∧ massK (inK U) = costI U ceMinus := by
  refine compute_kernel hd ho hb ?_ {p | ‖p‖ < 1}
    (measurableSet_lt continuous_norm.measurable measurable_const) ?_
  · have hm := (ceP_cont ho hb).measurable
    unfold Function.uncurry inK low hemi rad
    fun_prop
  · intro z p
    rw [inK,add_sub_cancel_right,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      diff_in]

theorem out_cost (hd : 1 ≤ d) (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    squareK (outK U) ∧ massK (outK U) = costI U cePlus := by
  refine compute_kernel hd ho hb ?_ {p | 1 < ‖p‖}
    (measurableSet_lt measurable_const continuous_norm.measurable) ?_
  · have hm := (ceP_cont ho hb).measurable
    unfold Function.uncurry outK high excess hemi rad
    fun_prop
  · intro z p
    rw [outK,add_sub_cancel_right,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      diff_out]

theorem hemi_int {m : ℕ} :
    Integrable (fun p : Euc m => √(1-‖p‖^2)) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  refine HasCompactSupport.intro (isCompact_closedBall (0:Euc m) 1) ?_
  intro p hp
  simp only [Metric.mem_closedBall,dist_zero_right, not_le] at hp
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith)

theorem hemi_integral (m : ℕ) : (∫ p : Euc m, hemi p) = J m / (2*π)^m := by
  unfold hemi rad
  unfold J
  rw [Measure.integral_comp_smul volume (fun p : Euc m => √(1-‖p‖^2)) (2*π),
    finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity)]
  ring

theorem plane_cost (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    squareK (planeK U) ∧ massK (planeK U) = J d / (2*π)^d * vol U := by
  have he (z p : Euc d) : ‖planeK U (z+p) p‖^2 = hemi p * ‖ceP U z‖^2 := by
    rw [planeK,add_sub_cancel_right,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      low,Real.sq_sqrt (by unfold hemi; positivity)]
  obtain ⟨hi,hv⟩ := cePlancherel ho.measurableSet hb.measure_lt_top
  rw [← hv,← integral_const_mul]
  refine integral_kernel ?_ ?_ (hi.const_mul _) ?_
  · have hm := (ceP_cont ho hb).measurable
    unfold Function.uncurry planeK low hemi rad
    fun_prop
  · intro z
    simp_rw [he]
    exact (hemi_int.comp_smul (show (2:ℝ)*π ≠ 0 by positivity)).mul_const _
  · intro z
    simp_rw [he]
    rw [integral_mul_const,hemi_integral]

end Axial
end Drum
end
