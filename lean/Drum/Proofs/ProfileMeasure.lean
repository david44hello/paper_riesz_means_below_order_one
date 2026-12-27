-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfilePattern

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Normal law induced by the approximating gradient. No positivity of
the perimeter is needed on exceptional initial indices. -/

def normalDensity (v : Euc d → ℝ) (y : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖grad v y‖ / perimeter v)

def normalMeasure (hd : 1 ≤ d) (v : Euc d → ℝ) : Measure (Euc d) :=
  if Trial v ∧ 0 < perimeter v then (volume.withDensity (normalDensity v)).map (normal hd v)
  else Measure.dirac (axis ⟨0,hd⟩)

variable {v : Euc d → ℝ}

theorem normal_meas (hd : 1 ≤ d) (hv : Trial v) : Measurable (normal hd v) :=
  (unit_meas hd).comp (grad_cont hv).measurable

theorem density_meas (hv : Trial v) : Measurable (normalDensity v) :=
  ((grad_cont hv).measurable.norm.div_const _).ennreal_ofReal

theorem normal_law (hd : 1 ≤ d) (v : Euc d → ℝ) :
    NormalLaw (normalMeasure hd v) := by
  unfold normalMeasure
  split
  · next h =>
    obtain ⟨hv,hp⟩ := h
    constructor
    · constructor
      rw [Measure.map_apply (normal_meas hd hv) MeasurableSet.univ,preimage_univ,
        withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      have he : (∫ y, ‖grad v y‖ / perimeter v) = 1 := by
        rw [integral_div]; exact div_self hp.ne'
      have hi := hv.grad_int.norm.div_const (perimeter v)
      unfold normalDensity
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun y => div_nonneg (norm_nonneg _) hp.le)),he,ENNReal.ofReal_one]
    · refine (ae_map_iff (normal_meas hd hv).aemeasurable
        (measurableSet_eq_fun measurable_norm measurable_const)).mpr ?_
      exact Eventually.of_forall fun _ => norm_unit hd _
  · exact ⟨inferInstance, by simp [ae_dirac_eq,axis_norm]⟩

theorem normal_integral (hd : 1 ≤ d) (hv : Trial v) (hp : 0 < perimeter v)
    {f : Euc d → ℝ} (hf : Continuous f) :
    (∫ y, ‖grad v y‖ * f (normal hd v y)) =
    perimeter v * ∫ n, f n ∂normalMeasure hd v := by
  rw [normalMeasure,ite_eq_left (show Trial v ∧ 0 < perimeter v from ⟨hv,hp⟩),
    integral_map (normal_meas hd hv).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (density_meas hv).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro y
  simp only [normalDensity,ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hp.le),smul_eq_mul]
  field_simp

theorem normal_test_int (hd : 1 ≤ d) (hv : Trial v) {f : Euc d → ℝ} (hf : Continuous f) :
    Integrable (fun y => ‖grad v y‖ * f (normal hd v y)) := by
  obtain ⟨R,_,h⟩ := unit_bound hf
  exact hv.grad_int.norm.mul_bdd (hf.measurable.comp (normal_meas hd hv)).aestronglyMeasurable
    (c := R) (Eventually.of_forall (fun y => h _ (norm_unit hd _)))

theorem normal_test_le (hd : 1 ≤ d) (v : Euc d → ℝ)
    {f : Euc d → ℝ} {R : ℝ} (hf : ∀ n, ‖n‖ = 1 → |f n| ≤ R) :
    |∫ n, f n ∂normalMeasure hd v| ≤ R := by
  let := (normal_law hd v).1
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const R)
    ((normal_law hd v).2.mono fun n hn => hf n hn)).trans_eq (by simp)

variable {U : ℕ → Set (Euc d)} {V : ℕ → Euc d → ℝ}
  {b : Bool} {H : ℕ → Euc d → ℝ} {L : Euc d → ℝ → ℝ} {J : Euc d → ℝ}

theorem perimeter_eventually (hf : Flat U) (hv : Approximate U V) :
    ∀ᶠ i in atTop, 0 < perimeter (V i) := by
  filter_upwards [scale_pos hf,hv.2.2.eventually (lt_mem_nhds zero_lt_one)] with i hi h
  exact (div_pos_iff_of_pos_right hi).mp h

theorem model_estimate (hd : 1 ≤ d) (hp : Projections d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (hv : Approximate U V)
    (h : Pattern U b H L) (hc : Continuous J) (he : ∀ e, ‖e‖ = 1 → ideal L e = J e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ i in atTop,
      |(∫ y, model hd b (V i) (H i) y) - perimeter (V i) *
        ∫ n, J n ∂normalMeasure hd (V i)| ≤
      ε * perimeter (V i) + B * (∫ y, oriented hd (U i) (V i) y) := by
  obtain ⟨δ,hδ,hq⟩ := Q_uniform hp (fun i => (hU i).1) h hc he hε
  obtain ⟨R,hR,hb⟩ := unit_bound hc
  let B := (phi 0 + R)/δ
  have hB : 0 < B := div_pos (add_pos (phi_pos _) hR) hδ
  refine ⟨B,?_⟩
  filter_upwards [perimeter_eventually hf hv,hq] with i hi hqi
  have h0 (y : Euc d) : |Q b (H i) y (normal hd (V i) y) - J (normal hd (V i) y)| ≤
      ε+B*flaw (U i) y (normal hd (V i) y) := by
    let n := normal hd (V i) y
    have hn : ‖n‖ = 1 := norm_unit hd _
    have hfl := flaw_nonneg hp (hU i).1 hn y
    rcases lt_or_ge (flaw (U i) y n) δ with ha|ha
    · exact (hqi y n hn ha).le.trans (le_add_of_nonneg_right (mul_nonneg hB.le hfl))
    obtain ⟨h1,h2⟩ := Q_bound hp (h.1 i) hn b y
    have h3 := mul_le_mul_of_nonneg_left ha hB.le
    rw [show B*δ = phi 0 + R by unfold B; field_simp] at h3
    exact (abs_sub _ _).trans ((add_le_add ((abs_of_nonneg h1).le.trans h2)
      (hb n hn)).trans (h3.trans (le_add_of_nonneg_left hε.le)))
  rw [← normal_integral hd (hv.1 i) hi hc, ← integral_sub (model_int hd hp (hv.1 i)
    (h.1 i) b).1 (normal_test_int hd (hv.1 i) hc), ← Real.norm_eq_abs]
  have hi' := (hv.1 i).grad_int.norm.const_mul ε
  have hj' := (oriented_int hd (hU i) (hv.1 i)).const_mul B
  unfold perimeter
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi' hj']
  refine norm_integral_le_of_norm_le (hi'.add hj') ?_
  refine Eventually.of_forall fun y => ?_
  simp only [model,oriented,← mul_sub,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (h0 y) (norm_nonneg (grad (V i) y))).trans_eq (by ring)

theorem model_limit (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (hv : Approximate U V)
    (h : Pattern U b H L) (hc : Continuous J) (he : ∀ e, ‖e‖ = 1 → ideal L e = J e) :
    Tendsto (fun i => (∫ y, model hd b (V i) (H i) y) / scale U i -
      (perimeter (V i) / scale U i) * ∫ n, J n ∂normalMeasure hd (V i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨B,hB⟩ := model_estimate hd hp hU hf hv h hc he (half_pos hε)
  have hi := (hv.2.2.const_mul (ε/2)).add ((orientation hd hp hr hU hf hv).const_mul B)
  rw [mul_one,mul_zero,add_zero] at hi
  filter_upwards [hB,scale_pos hf,hi.eventually (gt_mem_nhds (half_lt_self hε))]
    with i hbi hmi hi'
  rw [Real.dist_eq,sub_zero,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hmi]
  have H := div_le_div_of_nonneg_right hbi hmi.le
  rw [add_div,mul_div_assoc,mul_div_assoc B] at H
  exact H.trans_lt hi'

theorem test_limit (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (hv : Approximate U V)
    (h : Pattern U b H L) (hc : Continuous J) (he : ∀ e, ‖e‖ = 1 → ideal L e = J e) :
    Tendsto (fun i => (∫ x, weight b (U i) x * H i x) / scale U i -
      ∫ n, J n ∂normalMeasure hd (V i)) atTop (𝓝 0) := by
  let A i := ∫ n, J n ∂normalMeasure hd (V i)
  obtain ⟨R,hR,hb⟩ := unit_bound hc
  have h0 : Tendsto (fun i => (perimeter (V i) / scale U i - 1)*A i) atTop (𝓝 0) := by
    have h1 := (hv.2.2.sub_const 1).norm.mul_const R
    rw [sub_self,norm_zero,zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    refine Eventually.of_forall fun i => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (normal_test_le hd _ hb) (norm_nonneg _)
  have ht := transport hd hp hr hU hf hv h.1 b
  have hm := model_limit hd hp hr hU hf hv h hc he
  have H' := (ht.add hm).add h0
  rw [zero_add,zero_add] at H'
  refine H'.congr fun i => ?_
  unfold A
  ring

end Profile
end Drum
end
