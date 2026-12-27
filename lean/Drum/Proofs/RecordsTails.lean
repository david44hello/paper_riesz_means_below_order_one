-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsBasis
public import Drum.Proofs.Layer

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

theorem upper_integral {g : ℝ → ℝ} {s : Set ℝ} (hs : s ⊆ Ioo 0 E)
    (hup : ∀ t ∈ s, ∀ u ∈ Ioo 0 E, t ≤ u → u ∈ s)
    (h : ∀ a ∈ Icc 0 E, 0 ≤ ∫ t in a..E, g t) :
    0 ≤ ∫ t in s, g t := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨t,ht⟩ := he
  let a := sInf s
  have hb : ∀ t ∈ s, 0 ≤ t := fun t ht => (hs ht).1.le
  have ha : 0 ≤ a := le_csInf ⟨t,ht⟩ hb
  have ha' : a ≤ E := (csInf_le ⟨0,hb⟩ ht).trans (hs ht).2.le
  have hlo : Ioo a E ⊆ s := by
    intro u hu
    obtain ⟨x,hx,hxu⟩ := exists_lt_of_csInf_lt ⟨t,ht⟩ hu.1
    exact hup x hx u ⟨ha.trans_lt hu.1,hu.2⟩ hxu.le
  have hhi : s ⊆ Icc a E := fun x hx => ⟨csInf_le ⟨0,hb⟩ hx,(hs hx).2.le⟩
  have hset : s =ᵐ[volume] Ioc a E := by
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ a := by simp [ae_iff]
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := E), hn] with x h1 h2
    exact ⟨fun hx => ⟨(hhi hx).1.lt_of_ne h2.symm,(hhi hx).2⟩, fun hx => hlo (h1.mpr hx)⟩
  rw [setIntegral_congr_set hset, ← intervalIntegral.integral_of_le ha']
  exact h a ⟨ha,ha'⟩

/-- A nonnegative increasing weight preserves nonnegativity of tail integrals.
The weight need not be bounded at the right endpoint. -/
theorem weighted_tail {g w : ℝ → ℝ} (hE : 0 < E)
    (hg : IntervalIntegrable g volume 0 E)
    (hwg : IntervalIntegrable (fun t => w t * g t) volume 0 E)
    (hw : Measurable w) (hp : ∀ t ∈ Ioo 0 E, 0 ≤ w t) (hm : MonotoneOn w (Ioo 0 E))
    (h : ∀ a ∈ Icc 0 E, 0 ≤ ∫ t in a..E, g t) :
    0 ≤ ∫ t in (0:ℝ)..E, w t * g t := by
  let μ := volume.restrict (Ioo 0 E)
  let f := fun t r : ℝ => (Ioo 0 (w t)).indicator (fun _ => g t) r
  have hvg : Integrable g μ := ((intervalIntegrable_iff_integrableOn_Icc_of_le hE.le).mp
    hg).mono_set Ioo_subset_Icc_self
  have hv : Integrable (fun t => w t * g t) μ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hE.le).mp hwg).mono_set Ioo_subset_Icc_self
  have hfm : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) := by
    let D := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < w p.1}
    have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hw.comp measurable_fst))
    change AEStronglyMeasurable (D.indicator fun p => g p.1) (μ.prod volume)
    exact hvg.aestronglyMeasurable.comp_fst.indicator hD
  have hfi : Integrable (Function.uncurry f) (μ.prod volume) := by
    rw [integrable_prod_iff hfm]
    constructor
    · refine Eventually.of_forall fun t => ?_
      have hi : IntegrableOn (fun _ : ℝ => g t) (Ioo 0 (w t)) volume :=
        integrableOn_const (by finiteness)
      exact hi.integrable_indicator measurableSet_Ioo
    · refine hv.norm.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := E))] with t ht
      have heq : (fun y => ‖f t y‖) = (Ioo 0 (w t)).indicator (fun _ => ‖g t‖) := by
        funext y
        by_cases h' : y ∈ Ioo 0 (w t) <;> simp [f,h']
      simp only [Function.uncurry, heq,
        integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo, sub_zero,
        max_eq_left (hp t ht), smul_eq_mul, norm_mul, Real.norm_of_nonneg (hp t ht)]
  have he : (∫ t in (0:ℝ)..E, w t * g t) = ∫ t, ∫ r, f t r ∂volume ∂μ := by
    rw [intervalIntegral.integral_of_le hE.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := E))] with t ht
    simp only [f, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
      sub_zero, max_eq_left (hp t ht), smul_eq_mul]
  rw [he, integral_integral_swap hfi]
  apply integral_nonneg
  intro r
  let A := {t : ℝ | 0 < r ∧ r < w t}
  have hA : MeasurableSet A := by
    by_cases hr : 0 < r
    · simpa [A, hr] using (measurableSet_lt (measurable_const (a := r)) hw)
    · simp [A,hr]
  change 0 ≤ ∫ t in Ioo 0 E, A.indicator g t
  rw [setIntegral_indicator hA]
  refine upper_integral inter_subset_left ?_ h
  exact fun t ht u hu htu => ⟨hu,ht.2.1,ht.2.2.trans_le (hm ht.1 hu htu)⟩

theorem prefix_int {f : ℝ → ℝ} (hE : 0 < E) (hf : IntervalIntegrable f volume 0 E)
    (ht : t ∈ Icc 0 E) : IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hE.le).mp hf).mono_set
      (Icc_subset_Icc le_rfl ht.2))

theorem layer_compare {f g : ℝ → ℝ} (hE : 0 < E) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hf : IntervalIntegrable f volume 0 E)
    (hg : IntervalIntegrable g volume 0 E)
    (hwf : IntervalIntegrable (fun t => layer σ E t * f t) volume 0 E)
    (hwg : IntervalIntegrable (fun t => layer σ E t * g t) volume 0 E)
    (h : ∀ a ∈ Icc 0 E, (∫ t in (0:ℝ)..E, f t) - (∫ t in (0:ℝ)..a, f t) ≤
      (∫ t in (0:ℝ)..E, g t) - (∫ t in (0:ℝ)..a, g t)) :
    (∫ t in (0:ℝ)..E, layer σ E t * f t) ≤ (∫ t in (0:ℝ)..E, layer σ E t * g t) := by
  rw [← sub_nonneg, ← intervalIntegral.integral_sub hwg hwf]
  simp_rw [← mul_sub]
  refine weighted_tail (g := fun t => g t - f t) (w := layer σ E) hE (hg.sub hf)
    (by simp_rw [mul_sub]; exact hwg.sub hwf) ?_ ?_ ?_ ?_
  · unfold layer; fun_prop
  · intro t ht
    exact mul_nonneg hs.le (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).le
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2)
      (sub_le_sub_left hxy E) (sub_nonpos.mpr hs')) hs.le
  · intro a ha
    have hfa := prefix_int hE hf ha
    have hga := prefix_int hE hg ha
    rw [← intervalIntegral.integral_interval_sub_left (hg.sub hf) (hga.sub hfa),
      intervalIntegral.integral_sub hg hf,intervalIntegral.integral_sub hga hfa]
    linarith [h a ha]

theorem idx_cont (U : Set (Euc d)) : Continuous (index U) :=
  continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by unfold nu; positivity)))

theorem layer_idx (U : Set (Euc d)) (hs : 0 < σ) (E : ℝ) :
    IntervalIntegrable (fun t => layer σ E t * index U t) volume 0 E :=
  (layer_int hs E).mul_continuousOn (idx_cont U).continuousOn

theorem integral_idx (U : Set (Euc d)) (hE : 0 < E) :
    (∫ t in (0:ℝ)..E, index U t) = factor d 1 E * vol U := by
  simpa [layer, index, factor, nu] using layer_weyl d (vol U) zero_lt_one hE

end Records
end Drum
end
