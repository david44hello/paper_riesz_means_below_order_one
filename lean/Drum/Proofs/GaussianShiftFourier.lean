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

/-! ### The Fourier expression for the symmetric difference -/

def ind (U : Set (Euc d)) := U.indicator (fun _ => (1 : ℂ))

lemma ind_int {U : Set (Euc d)} (ho : IsOpen U) (hf : volume U < ⊤) :
    Integrable (ind U) :=
  (integrable_indicator_iff ho.measurableSet).mpr (integrableOn_const hf.ne)

lemma ind_two {U : Set (Euc d)} (ho : IsOpen U) (hf : volume U < ⊤) :
    MemLp (ind U) 2 :=
  memLp_indicator_const 2 ho.measurableSet.nullMeasurableSet 1 (Or.inr hf.ne)

theorem ceP_integrable {U : Set (Euc d)} (ho : IsOpen U) (hf : volume U < ⊤) :
    Integrable (fun ξ => ‖ceP U ξ‖ ^ 2) :=
  (plancherel_core (ind_int ho hf) (ind_two ho hf)).1

lemma translate_fourier (U : Set (Euc d)) (q ξ : Euc d) :
    ceP (translateSet U q) ξ = Real.fourierChar (-⟪q, ξ⟫) • ceP U ξ := by
  have he : ind (translateSet U q) = ind U ∘ (fun v => v + -q) := by
    funext x
    simp [ind, Function.comp, translateSet, Set.indicator, sub_eq_add_neg]
  change 𝓕 (ind (translateSet U q)) ξ = _
  rw [he, ← inner_neg_left]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ (Euc d)) (ind U) (-q)) ξ

lemma fourier_diff {f g : Euc d → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : Euc d) :
    𝓕 (f - g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  have hi (u : Euc d → ℂ) (hu : Integrable u) :
      Integrable (fun x => Real.fourierChar (-⟪x, ξ⟫) • u x) := by
    have hc : Continuous (fun x => Real.fourierChar (-⟪x, ξ⟫)) :=
      Real.continuous_fourierChar.comp ((continuous_id.inner continuous_const).neg)
    refine hu.norm.mono' (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by simp [Circle.smul_def]
  rw [Real.fourier_eq, Real.fourier_eq f, Real.fourier_eq g,
    ← integral_sub (hi f hf) (hi g hg)]
  simp only [Pi.sub_apply, smul_sub]

lemma phase_sq (a : ℝ) (w : ℂ) :
    ‖w - Real.fourierChar (-a) • w‖ ^ 2 =
      2 * (1 - cos (2 * π * a)) * ‖w‖ ^ 2 := by
  rw [Circle.smul_def, smul_eq_mul, ← one_sub_mul, norm_mul, mul_pow]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, one_mul, Complex.conj_re,
    Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, mul_neg, Real.cos_neg]
  ring

theorem gap_fourier {U : Set (Euc d)} (ho : IsOpen U) (hf : volume U < ⊤) (q : Euc d) :
    shiftGap U q = ∫ ξ, 2 * (1 - cos (2 * π * ⟪q, ξ⟫)) * ‖ceP U ξ‖ ^ 2 := by
  let V := translateSet U q
  have hV : IsOpen V := ho.preimage (continuous_id.sub (continuous_const (y := q)))
  have hv : volume V < ⊤ := by
    have he : V = (fun x => x + -q) ⁻¹' U := by ext; simp [V, translateSet, sub_eq_add_neg]
    rw [he, measure_preimage_add_right]
    exact hf
  have hP := (plancherel_core ((ind_int ho hf).sub (ind_int hV hv))
    ((ind_two ho hf).sub (ind_two hV hv))).2
  have hsp : (∫ x, ‖(ind U - ind V) x‖ ^ 2) = shiftGap U q := by
    let S := (U \ V) ∪ (V \ U)
    have hs : MeasurableSet S := (ho.measurableSet.diff hV.measurableSet).union
      (hV.measurableSet.diff ho.measurableSet)
    have he (x : Euc d) : ‖(ind U - ind V) x‖ ^ 2 = S.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hu : x ∈ U <;> by_cases hv' : x ∈ V <;> simp [ind, S, hu, hv']
    simp_rw [he]
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [← hsp, ← hP]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_diff (ind_int ho hf) (ind_int hV hv)]
  change ‖ceP U ξ - ceP (translateSet U q) ξ‖ ^ 2 = _
  rw [translate_fourier, phase_sq]

end GaussianShift
end Drum
end
