-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionCore

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

open scoped FourierTransform

/-! ## Plancherel on the form core and the zero-extended constant -/

def indicatorU (U : Set (Euc d)) := U.indicator (fun _ => (1 : ℂ))

theorem indicatorInt (hU : IsFiniteVolOpen U) : Integrable (indicatorU U) :=
  (integrable_indicator_iff hU.1.measurableSet).mpr
    (integrableOn_const (hs := ne_of_lt hU.2.2))

theorem indicatorLp (hU : IsFiniteVolOpen U) : MemLp (indicatorU U) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (indicatorInt hU).aestronglyMeasurable).mpr
  have he : (fun x => ‖indicatorU U x‖ ^ 2) = U.indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ U <;> simp [indicatorU, hx]
  rw [he]
  exact (integrable_indicator_iff hU.1.measurableSet).mpr
    (integrableOn_const (hs := ne_of_lt hU.2.2))

theorem hatCont {f : Euc d → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc d)) Real.continuous_fourierChar
    continuous_inner hf

theorem hatApply (f : Euc d → ℂ) (ξ : Euc d) :
    𝓕 f ξ = ∫ x, Real.fourierChar (-⟪x,ξ⟫) • f x := rfl

theorem hatP (hU : IsFiniteVolOpen U) : 𝓕 (indicatorU U) = P U := by
  funext ξ
  rw [hatApply, P, ← integral_indicator hU.1.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ U
  · simp only [indicatorU, indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, mul_one, real_inner_comm ξ x]
    push_cast
    congr 1
    ring
  · simp [indicatorU, hx]

theorem massP (hU : IsFiniteVolOpen U) :
    (∫ ξ, ‖P U ξ‖ ^ 2) = vol U := by
  rw [← hatP hU, (plancherel_core (indicatorInt hU) (indicatorLp hU)).2]
  have he : (fun x => ‖indicatorU U x‖ ^ 2) = U.indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ U <;> simp [indicatorU, hx]
  rw [he, integral_indicator hU.1.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem phaseInt {f : Euc d → ℂ} (hf : Integrable f) (ξ : Euc d) :
    Integrable (fun x => Real.fourierChar (-⟪x,ξ⟫) • f x) := by
  have hc : Continuous (fun x : Euc d => Real.fourierChar (-⟪x,ξ⟫)) :=
    Real.continuous_fourierChar.comp (by fun_prop)
  refine hf.mono (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall (fun x => ?_))
  simp [Circle.smul_def]

theorem hatSub {f g : Euc d → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g := by
  funext ξ
  simp only [Pi.sub_apply, hatApply, smul_sub]
  exact integral_sub (phaseInt hf ξ) (phaseInt hg ξ)

theorem residualCore (hU : IsFiniteVolOpen U) {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    Integrable (fourierResidual U (testHat v)) ∧
    (∫ ξ, fourierResidual U (testHat v) ξ) = ∫ x in U, (1-v x)^2 := by
  have h := plancherel_core ((indicatorInt hU).sub (toC_integrable hv))
    ((indicatorLp hU).sub (toC_memLp hv))
  rw [hatSub (indicatorInt hU) (toC_integrable hv), hatP hU] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← integral_indicator hU.1.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ U
  · simp only [Pi.sub_apply, indicatorU, indicator_of_mem hx, toC,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have hz : v x = 0 := by
      by_contra hne
      exact hx (hv.2.2 (subset_tsupport _ (Function.mem_support.mpr hne)))
    simp [indicatorU, toC, hx, hz]

theorem corePlancherel (hU : IsFiniteVolOpen U) : CorePlancherel U := by
  intro v hv s
  obtain ⟨hi, he⟩ := residualCore hU hv
  have hj : Integrable (fun ξ => kinetic ξ * ‖testHat v ξ‖ ^ 2) := (energy_eq_fourier hv).1
  have henergy : energy v = ∫ ξ, kinetic ξ * ‖testHat v ξ‖ ^ 2 := (energy_eq_fourier hv).2
  change _ = ∫ ξ, fourierResidual U (testHat v) ξ + s * kinetic ξ * ‖testHat v ξ‖ ^ 2
  simp_rw [mul_assoc s (kinetic _)]
  rw [integral_add hi (hj.const_mul _), integral_const_mul, he, ← henergy]
  rfl

end Projection

end Drum
end
