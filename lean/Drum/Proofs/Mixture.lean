-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount
public import Drum.Proofs.MixtureTransform

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Mixture

/-- The scale w is r^(-1/2) with r = x⁴. -/
def scale (x : ℝ) : ℝ := (x ^ 2)⁻¹

def density (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Z⁻¹ * moment 2 x)

def law : Measure ℝ :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity density).map scale

theorem scale_meas : Measurable scale := by unfold scale; fun_prop
theorem density_meas : Measurable density := by unfold density moment den; fun_prop

theorem law_nonneg : ∀ᵐ w ∂law, 0 ≤ w := by
  unfold law
  rw [ae_map_iff scale_meas.aemeasurable (show MeasurableSet (Ici (0 : ℝ)) from measurableSet_Ici)]
  exact Eventually.of_forall fun x => inv_nonneg.mpr (sq_nonneg x)

theorem law_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂law) = Z⁻¹ * ∫ x in Ioi (0 : ℝ), moment 2 x * f (scale x) := by
  unfold law
  have hfin : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), density x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_map scale_meas.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul density_meas hfin,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  have hz := Z_pos
  have hd := den_pos x
  have hm : 0 ≤ moment 2 x := by unfold moment; positivity
  change (density x).toReal • f (scale x) = Z⁻¹ * (moment 2 x * f (scale x))
  rw [density, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

theorem law_probability : IsProbabilityMeasure law := by
  have h := law_integral (f := fun _ => (1 : ℝ)) measurable_const
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, moment2, inv_mul_cancel₀ Z_pos.ne'] at h
  have hlt := (ENNReal.toReal_pos_iff.mp (show 0 < (law univ).toReal by rw [h]; norm_num)).2
  exact ⟨by rw [← ENNReal.ofReal_toReal hlt.ne, h, ENNReal.ofReal_one]⟩

theorem law_mean : (∫ w, w ∂law) = 8 / (3 * √3) := by
  have hi : (∫ x in Ioi (0 : ℝ), moment 2 x * scale x) = ∫ x in Ioi (0 : ℝ), moment 0 x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    have hd := den_pos x
    unfold moment scale
    field_simp
  rw [law_integral (f := fun w => w) measurable_id, hi, moment0, Z]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem law_integrable : Integrable (fun w => w) law := by
  by_contra he
  have h := law_mean
  rw [integral_undef he] at h
  exact (show (0 : ℝ) < 8 / (3 * √3) by positivity).ne h

theorem law_transform (t : ℝ) (ht : 0 ≤ t) :
    ceG t = ∫ w, (w * t) ^ 2 / (1 + (w * t) ^ 2) ∂law := by
  rw [law_integral (by fun_prop : Measurable (fun w : ℝ => (w * t) ^ 2 / (1 + (w * t) ^ 2)))]
  have he : (∫ x in Ioi (0 : ℝ), moment 2 x * ((scale x * t) ^ 2 / (1 + (scale x * t) ^ 2))) =
      ∫ x in Ioi (0 : ℝ), T (√t) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    unfold T scale
    rw [show √t ^ 4 = t ^ 2 by rw [show 4 = 2 * (2 : ℕ) by norm_num, pow_mul, Real.sq_sqrt ht]]
    have hd : 0 < x ^ 4 + t ^ 2 := by positivity
    field_simp
  rw [he, transform (Real.sqrt_nonneg t), inv_mul_cancel_left₀ Z_pos.ne',
    show √t ^ 3 = t * √t by rw [pow_succ, Real.sq_sqrt ht]]
  rfl

end Mixture

/-- Section 5, (un:mix), in the exact probability and scale convention of UpperCount. -/
theorem countMixtureInput_proof : CountMixtureInput :=
  ⟨Mixture.law, Mixture.law_probability, Mixture.law_nonneg, Mixture.law_integrable,
    Mixture.law_mean, Mixture.law_transform⟩

end Drum
end
