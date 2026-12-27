-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialWeight
public import Drum.Proofs.AxialFourier

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

def cut (U : Set (Euc d)) (n : ℕ) := U ∩ Metric.ball 0 (n:ℝ)
theorem cut_open (ho : IsOpen U) (n : ℕ) : IsOpen (cut U n) := ho.inter Metric.isOpen_ball
theorem cut_bd (U : Set (Euc d)) (n : ℕ) : Bornology.IsBounded (cut U n) :=
  Metric.isBounded_ball.subset inter_subset_right
theorem cut_mono (U : Set (Euc d)) : Monotone (cut U) :=
  fun _ _ h => inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.mpr h))
theorem cut_union (U : Set (Euc d)) : ⋃ n, cut U n = U := by
  ext x
  simp only [mem_iUnion,cut,mem_inter_iff]
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => by
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact ⟨n,h,hn⟩⟩

theorem cut_volume (hf : volume U < ⊤) :
    Tendsto (fun n => vol (cut U n)) atTop (𝓝 (vol U)) := by
  have ht := tendsto_measure_iUnion_atTop (μ := volume) (cut_mono U)
  rw [cut_union] at ht
  exact (ENNReal.tendsto_toReal hf.ne).comp ht

theorem ceP_cut (ho : IsOpen U) (hf : volume U < ⊤) (ξ : Euc d) :
    Tendsto (fun n => ceP (cut U n) ξ) atTop (𝓝 (ceP U ξ)) := by
  let f : Euc d → ℂ := fun x => Real.fourierChar (-⟪x,ξ⟫) • (1:ℂ)
  have he (S : Set (Euc d)) (hs : IsOpen S) : ceP S ξ = ∫ x in S, f x := by
    rw [ceP, Real.fourier_eq, ← integral_indicator hs.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx,f]
  have hi : IntegrableOn f U := by
    have hm : Continuous f := by unfold f; fun_prop
    refine (integrableOn_const (C := (1:ℝ)) hf.ne).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp [f,Circle.smul_def]
  have h := tendsto_setIntegral_of_monotone (fun n => (cut_open ho n).measurableSet)
    (cut_mono U) (f := f) (μ := volume) (by rwa [cut_union])
  rw [cut_union] at h
  simp_rw [fun n => he _ (cut_open ho n),he _ ho]
  exact h

theorem weighted_int (hd : 2 ≤ d) (ho : IsOpen U) (hf : volume U < ⊤) (e : Euc d) (E : ℝ) :
    Integrable (fun ξ => ceWeight d (ceR e ξ / √E) * ‖ceP U ξ‖^2) := by
  have hi := (cePlancherel ho.measurableSet hf).1
  have hm : Continuous (fun ξ => ceWeight d (ceR e ξ / √E)) := by
    apply (weight_cont hd).comp
    unfold ceR; fun_prop
  refine (hi.const_mul (wmax d)).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ξ => ?_
  obtain ⟨h1,h2⟩ := weight_bound hd (ceR e ξ / √E)
  rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem weighted_cont (hd : 2 ≤ d) (ho : IsOpen U) (hf : volume U < ⊤) (e : Euc d)
    (hE : 0 < E) : ContinuousAt (weighted U e) E := by
  have hi := (cePlancherel ho.measurableSet hf).1
  refine continuousAt_of_dominated
    (F := fun t ξ => ceWeight d (ceR e ξ / √t) * ‖ceP U ξ‖^2)
    (Eventually.of_forall fun t => (weighted_int hd ho hf e t).aestronglyMeasurable)
    ?_ (hi.const_mul (wmax d)) ?_
  · exact Eventually.of_forall fun t => ae_of_all _ fun ξ => by
      obtain ⟨h1,h2⟩ := weight_bound hd (ceR e ξ / √t)
      rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · refine ae_of_all _ fun ξ => ?_
    exact ((weight_cont hd).continuousAt.comp
      (continuousAt_const.div continuousAt_id.sqrt (Real.sqrt_pos.mpr hE).ne')).mul continuousAt_const

/-- The part of the Fourier mass not shared with the limit tends to zero.
Only a one-sided weighted bound is needed in the exhaustion. -/
theorem exhaust_weighted (hd : 2 ≤ d) (ho : IsOpen U) (hf : volume U < ⊤)
    (e : Euc d) (a : ℝ) (ha : ∀ᶠ n in atTop,
      a ≤ vol (cut U n) + weighted (cut U n) e 1) :
    a ≤ vol U + weighted U e 1 := by
  let f := fun ξ => ‖ceP U ξ‖^2
  let g := fun n ξ => ‖ceP (cut U n) ξ‖^2
  let m := fun n ξ => min (f ξ) (g n ξ)
  have hi : Integrable f := (cePlancherel ho.measurableSet hf).1
  have hg (n : ℕ) : Integrable (g n) ∧ (∫ ξ, g n ξ) = vol (cut U n) :=
    cePlancherel (cut_open ho n).measurableSet (cut_bd U n).measure_lt_top
  have hm (n : ℕ) : Integrable (m n) := by
    refine hi.mono' (hi.aestronglyMeasurable.inf (hg n).1.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _) : 0 ≤ m n ξ)]
    exact min_le_left _ _
  have ht : Tendsto (fun n => ∫ ξ, m n ξ) atTop (𝓝 (vol U)) := by
    have he : (∫ ξ, f ξ) = vol U := (cePlancherel ho.measurableSet hf).2
    rw [← he]
    refine tendsto_integral_of_dominated_convergence f (fun n => (hm n).aestronglyMeasurable) hi
      (fun n => ae_of_all _ fun ξ => ?_) (ae_of_all _ fun ξ => ?_)
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _) : 0 ≤ m n ξ)]
      exact min_le_left _ _
    · have h : Tendsto (fun n => g n ξ) atTop (𝓝 (f ξ)) :=
        (ceP_cut ho hf ξ).norm.pow 2
      simpa [m] using (tendsto_const_nhds (x := f ξ)).min h
  have hv := cut_volume hf
  have hlim := (hv.add (tendsto_const_nhds (x := weighted U e 1))).add
    ((hv.sub ht).const_mul (wmax d))
  rw [sub_self,mul_zero,add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [ha] with n hn
  let w := fun ξ => ceWeight d (ceR e ξ / √1)
  have hw : Integrable (fun ξ => w ξ * f ξ) := weighted_int hd ho hf e 1
  have hgw : Integrable (fun ξ => w ξ * g n ξ) :=
    weighted_int hd (cut_open ho n) (cut_bd U n).measure_lt_top e 1
  have hdiff : Integrable (fun ξ => g n ξ - m n ξ) := (hg n).1.sub (hm n)
  have hcmp : (∫ ξ, w ξ * g n ξ) ≤
      ∫ ξ, w ξ * f ξ + wmax d * (g n ξ - m n ξ) := by
    refine integral_mono hgw (hw.add (hdiff.const_mul _)) fun ξ => ?_
    dsimp only
    obtain ⟨h1,h2⟩ := (show 0 ≤ w ξ ∧ w ξ ≤ wmax d from weight_bound hd _)
    have hm1 : m n ξ ≤ g n ξ := min_le_right _ _
    have hm2 : m n ξ ≤ f ξ := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_left hm2 h1, mul_le_mul_of_nonneg_right h2
      (sub_nonneg.mpr hm1)]
  rw [integral_add hw (hdiff.const_mul _),integral_const_mul,integral_sub (hg n).1 (hm n),
    (hg n).2] at hcmp
  exact hn.trans (by rw [add_assoc]; exact add_le_add le_rfl hcmp)

end Axial
end Drum
end
