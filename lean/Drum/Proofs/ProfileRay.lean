-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileTransport

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! The scalar level law along projected segments. -/

def ray (f : ℝ → ℝ) (a : ℝ) := max a 0 * ∫ l in unitInterval, f ((1-l)*a)

theorem ray_formula {f : ℝ → ℝ} (a : ℝ) (ha : 0 < a) :
    ray f a = ∫ s in Ioc (0:ℝ) a, f s := by
  unfold ray unitInterval
  rw [max_eq_left ha.le,← intervalIntegral.integral_of_le zero_le_one]
  have h (l : ℝ) : f ((1-l)*a) = (fun t => f (a*t)) (1-l) := by rw [mul_comm]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left (fun t => f (a*t)) 1,sub_self,sub_zero,
    intervalIntegral.integral_comp_mul_left f ha.ne',mul_zero,mul_one,smul_eq_mul,
    mul_inv_cancel_left₀ ha.ne',intervalIntegral.integral_of_le ha.le]

theorem scalar_ray {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    Measurable (ray f) ∧ Integrable (fun a => phi a * ray f a) ∧
      (∫ a, phi a * ray f a) = ∫ t in Ioi (0:ℝ), (1 - cdf t) * f t := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let F (a t : ℝ) := phi a * (Ici t).indicator (fun _ => f t) a
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    simp only [Set.indicator,Set.mem_Ici]
    have := phi_cont.measurable
    exact (this.comp measurable_fst).mul
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hf.comp measurable_snd)
        measurable_const)
  have he (a t : ℝ) : F a t = phi a * (Iic a).indicator f t := by
    by_cases h : t ≤ a <;> simp [F,Set.indicator,h]
  have hi (a : ℝ) : Integrable (F a) μ := by
    have ht : IntegrableOn f (Ioc (0:ℝ) a) := by
      refine (integrableOn_const (C:=(1:ℝ)) (by simp)).mono'
        hf.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]
      exact (hb _).2
    simp_rw [show F a = fun t => phi a * (Iic a).indicator f t from funext (he a)]
    apply Integrable.const_mul
    rw [integrable_indicator_iff measurableSet_Iic]
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact ht

  have hm : Measurable (ray f) := by
    have h : Measurable (fun x : ℝ × ℝ => f ((1-x.2)*x.1)) := hf.comp (by fun_prop)
    exact (measurable_id.max measurable_const).mul
      (h.stronglyMeasurable.integral_prod_right (ν := intervalVol)).measurable
  have h0 (a t : ℝ) : 0 ≤ F a t := by
    rw [he]
    exact mul_nonneg (phi_pos _).le (Set.indicator_nonneg (fun t _ => (hb t).1) _)
  have hl (a : ℝ) : (∫ t, F a t ∂μ) = phi a * ray f a := by
    unfold μ
    simp_rw [he]
    rw [integral_const_mul,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
    rcases lt_or_ge 0 a with h|h
    · rw [ray_formula _ h]
    · simp [Set.Ioc_eq_empty_of_le h,ray,max_eq_right h]
  have hbound (a : ℝ) : ray f a ≤ max a 0 := by
    unfold ray
    refine mul_le_of_le_one_right (le_max_right _ _) ?_
    have hv : Integrable (fun _ : ℝ => (1:ℝ)) intervalVol :=
      integrableOn_const (by simp [unitInterval])
    refine (integral_mono_of_nonneg (Eventually.of_forall fun t => (hb ((1-t)*a)).1)
      hv (Eventually.of_forall fun t => (hb ((1-t)*a)).2)).trans_eq ?_
    norm_num [intervalVol,unitInterval,Real.volume_real_Ioc]
  have hj : Integrable (fun a => phi a * ray f a) := by
    refine phi_positive_part.1.mono' (phi_cont.measurable.mul hm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun a => ?_
    have hnn : 0 ≤ phi a * ray f a := (integral_nonneg (μ := μ) (h0 a)).trans_eq (hl a)
    rw [Real.norm_eq_abs,abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hbound a) (phi_pos _).le
  have hk : Integrable (Function.uncurry F) (volume.prod μ) :=
    prod_nonneg hF h0 hi (by simpa only [hl] using hj)
  refine ⟨hm,hj,?_⟩
  have h := integral_integral_swap hk
  simp_rw [hl] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
  have hr (a : ℝ) : F a t = (Ici t).indicator phi a * f t := by
    by_cases h : t ≤ a <;> simp [F,Set.indicator,h]
  dsimp only
  simp_rw [hr]
  rw [integral_mul_const,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,cdf_tail]

theorem projected_ray (hp : Projections d) {n : Euc d} (hn : ‖n‖ = 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    (∫ z, G z * max ⟪z,n⟫ 0 * ∫ l in unitInterval, f ((1-l)*⟪z,n⟫)) =
      ∫ t in Ioi (0:ℝ), (1 - cdf t) * f t := by
  obtain ⟨hm,hi,h⟩ := scalar_ray hf hb
  simp_rw [mul_assoc (G _) (max _ 0)]
  exact (hp.2.2.2.2 n hn (ray f) hm hi).2.trans h

end Profile
end Drum
end
