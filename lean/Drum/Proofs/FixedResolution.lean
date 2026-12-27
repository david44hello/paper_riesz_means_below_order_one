-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedContent
public import Drum.Proofs.FixedAtoms
public import Drum.Proofs.FixedDensity

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Return from the compact interval to the nonnegative energy axis -/

def finitePart : Set SpecI := {y | 0 < y.val}

theorem finitePart_measurable : MeasurableSet finitePart :=
  (isOpen_lt continuous_const continuous_subtypeVal).measurableSet

def spectralEnergy (y : SpecI) : ℝ := y.val⁻¹ - 1

theorem spectralEnergy_measurable : Measurable spectralEnergy := by
  unfold spectralEnergy
  fun_prop

theorem spectralEnergy_nonneg {y : SpecI} (hy : y ∈ finitePart) : 0 ≤ spectralEnergy y := by
  exact sub_nonneg.mpr (one_le_inv₀ hy |>.mpr y.property.2)

theorem kernel_energy {s : ℝ} (hs : 0 < s) {y : SpecI} (hy : y ∈ finitePart) :
    (1 + s * spectralEnergy y)⁻¹ = kernel s y := by
  have he : 0 < 1 + s * spectralEnergy y :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le (spectralEnergy_nonneg hy))
  rw [kernel, eq_div_iff (kernel_denom_pos hs y).ne', inv_mul_eq_div, div_eq_iff he.ne']
  unfold spectralEnergy
  change 0 < y.val at hy
  field_simp

def energyMeasure (U : Set (Euc d)) (ν : SpectralProb) : Measure ℝ :=
  volume U • ((ν : Measure SpecI).restrict finitePart).map spectralEnergy

theorem energyMeasure_mass_le (U : Set (Euc d)) (ν : SpectralProb) :
    energyMeasure U ν univ ≤ volume U := by
  rw [energyMeasure, smul_apply, smul_eq_mul, Measure.map_apply spectralEnergy_measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right zero_le prob_le_one

theorem energyMeasure_support (U : Set (Euc d)) (ν : SpectralProb) :
    energyMeasure U ν (Iio 0) = 0 := by
  have h : spectralEnergy ⁻¹' Iio 0 ∩ finitePart = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
      (spectralEnergy_nonneg hy.2).not_gt hy.1
  rw [energyMeasure, smul_apply, Measure.map_apply spectralEnergy_measurable measurableSet_Iio,
    Measure.restrict_apply (measurableSet_Iio.preimage spectralEnergy_measurable), h,
    measure_empty, smul_zero]

theorem energyMeasure_response (U : Set (Euc d)) (ν : SpectralProb) {s : ℝ} (hs : 0 < s) :
    (∫ z, (1 + s * z)⁻¹ ∂energyMeasure U ν) = response (vol U) s ν := by
  rw [energyMeasure, integral_smul_measure, smul_eq_mul, response, vol,
    integral_map_of_stronglyMeasurable spectralEnergy_measurable
      ((by fun_prop : Measurable (fun z : ℝ => (1 + s * z)⁻¹)).stronglyMeasurable)]
  have hz (y : SpecI) (hy : y ∉ finitePart) : kernel s y = 0 := by
    have he : y.val = 0 := le_antisymm (le_of_not_gt hy) y.property.1
    simp [kernel, he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact congrArg _ (setIntegral_congr_fun finitePart_measurable (fun _ hy => kernel_energy hs hy))

/-- The total mass of this measure is forced by the zero-time limit. -/
theorem mass_of_response (hU : IsFiniteVolOpen U) {μ : Measure ℝ}
    (hfin : μ univ ≤ volume U) (hn : μ (Iio 0) = 0)
    (he : ∀ s : ℝ, 0 < s → vol U - loss U s = ∫ z, (1 + s * z)⁻¹ ∂μ) :
    μ univ = volume U := by
  have hm := lt_of_le_of_lt hfin hU.2.2
  have hμ : IsFiniteMeasure μ := ⟨hm⟩
  have hp : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, Iio] using hn
  have ht : Tendsto (fun s => ∫ z, (1 + s * z)⁻¹ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun s => ?_) ?_ (integrable_const _) ?_
    · exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [hp] with z hz
      have h : 1 ≤ 1 + s * z := le_add_of_nonneg_right (mul_nonneg (le_of_lt hs) hz)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
      exact inv_le_one_of_one_le₀ h
    · refine Eventually.of_forall fun z => ?_
      have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((h0.mul_const z).const_add 1).inv₀ (by simp)
  rw [integral_const, smul_eq_mul, mul_one, Measure.real] at ht
  have hl := (loss_zero_limit hU).const_sub (vol U)
  rw [sub_zero] at hl
  have heq : vol U = (μ univ).toReal := tendsto_nhds_unique_of_eventuallyEq hl ht
    (Eventually.mono self_mem_nhdsWithin fun s hs => he s hs)
  rw [← ENNReal.ofReal_toReal hm.ne, ← heq, vol, ENNReal.ofReal_toReal hU.2.2.ne]

/-- Scalar spectral measure of the constant vector, obtained directly
from the finite-dimensional restrictions of the given variational cost. -/
theorem exists_resolves (hU : IsFiniteVolOpen U) : ∃ μ, Resolves U μ := by
  obtain ⟨ν, hν⟩ := compact_response hU
  have hs := energyMeasure_support U ν
  have he (s : ℝ) (hs : 0 < s) :
      vol U - loss U s = ∫ z, (1 + s * z)⁻¹ ∂energyMeasure U ν :=
    (hν s hs).symm.trans (energyMeasure_response U ν hs).symm
  exact ⟨_, mass_of_response hU (energyMeasure_mass_le U ν) hs he, hs, he⟩

theorem resolventExistence_proof : ResolventExistence := by
  intro d hd U hU
  exact exists_resolves hU

end Fixed
end Drum
end
