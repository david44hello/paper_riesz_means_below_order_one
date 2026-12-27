-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatBounded

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier HeatDomain
variable {d : ℕ} {U : Set (Euc d)} {t : ℝ}

/-- The kernel hypotheses used for saturation of the heat trace. -/
theorem facts (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    KernelFacts U (heatKernelRows d U) := by
  have hn := nonempty_of_measure_ne_zero hU.2.1.ne'
  have hi (s : ℝ) (x : Euc d) (hx : x ∉ U) :
      kernel U s x x = 0 := kernel_supported (fun h => hx h.1)
  refine ⟨fun t _ => kernel_nonneg U t,fun t ht => ⟨_, ?_,kernel_le_peak U ht⟩,
    fun t _ => kernel_symm U t,fun _ ht => measurable_kernelPair hU.1 ht,
    heatRows d hd U hU,?_,?_,?_⟩
  · positivity
  · intro s hs
    have h := integrable_diag hU.1 hU.2.2.ne hs
    have he : U.indicator (fun x => kernel U s x x) = (fun x => kernel U s x x) := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, hi]
    exact he ▸ (integrable_indicator_iff hU.1.measurableSet).mpr h
  · intro s hs
    have h := hasSum_heatTrace (by omega) hU.1 hn hU.2.2.ne hs
    unfold diagonalIntegral at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hi s)] at h
    exact h
  · intro s t hs ht x z
    unfold heatKernelRows
    rw [kernel_compose hU.1 hs ht,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [kernel_supported (U := U) (t := s) (x := x) (y := y) (fun h => hy h.2.1), zero_mul])]

def pair (f : Euc d → ℝ) (U : Set (Euc d)) (t : ℝ) (w : Euc d × Euc d) :=
  f w.1 * (f w.2 * kernelPair U t w)

lemma pair_bound (U : Set (Euc d)) (ht : 0 < t) (f : Euc d → ℝ) (w : Euc d × Euc d) :
    ‖pair f U t w‖ ≤ (‖f w.1‖ * ‖f w.2‖) * (4*Real.pi*t)^(-(d:ℝ)/2) := by
  unfold pair kernelPair
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (kernel_nonneg _ _ _ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_le_peak U ht _ _) (by positivity)

lemma pair_meas {f : Euc d → ℝ} (hf : Continuous f)
    (ho : IsOpen U) (ht : 0 < t) : Measurable (pair f U t) :=
  (hf.measurable.comp measurable_fst).mul
    ((hf.measurable.comp measurable_snd).mul (measurable_kernelPair ho ht))

lemma pair_integral {f : Euc d → ℝ} (hf : Continuous f) (hi : Integrable f)
    (ho : IsOpen U) (ht : 0 < t) :
    (∫ w, pair f U t w ∂(volume.prod volume)) = l2Inner f (applyHeat (heatKernelRows d U) t f) := by
  have hh : Integrable (pair f U t) (volume.prod volume) :=
    ((hi.norm.mul_prod hi.norm).mul_const _).mono' (pair_meas hf ho ht).aestronglyMeasurable
      (ae_of_all _ (pair_bound U ht f))
  rw [integral_prod _ hh]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [pair, applyHeat, l2Inner, heatKernelRows, kernelPair]
  rw [integral_const_mul]

theorem tangent_all (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    HeatTangent U (heatKernelRows d U) := by
  intro t ht r f hf
  have hc := hf.1.continuous
  have hi : Integrable f := hc.integrable_of_hasCompactSupport hf.2.1
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.prod volume) (F := fun n => pair f (sectionAt U n) t) (f := pair f U t)
    (fun w => (‖f w.1‖ * ‖f w.2‖) * (4*Real.pi*t)^(-(d:ℝ)/2))
    (fun n => (pair_meas hc (section_open hU.1 n) ht).aestronglyMeasurable)
    ((hi.norm.mul_prod hi.norm).mul_const _) (fun n => ae_of_all _ (pair_bound _ ht f))
    (ae_of_all _ fun w => by
      have e (n : ℕ) : kernelPair (sectionAt U n) t w = stage (sectionAt U n) t w.1 w.2 :=
        kernel_of_bounded (section_open hU.1 n) (section_bounded U n) _ _ _
      simp only [pair,e]
      exact ((tendsto_kernel hU.1 t w.1 w.2).const_mul (f w.2)).const_mul (f w.1))
  rw [← pair_integral hc hi hU.1 ht]
  apply ge_of_tendsto h
  have hn := nonempty_of_measure_ne_zero hU.2.1.ne'
  filter_upwards [eventually_regular (by omega) hU.1 hn,
      eventually_mem_testFunctions_inter_ball (U := U) (u := f) hf] with n hr hv
  rw [pair_integral hc hi (section_open hU.1 n) ht]
  exact bounded_tangent hr t ht r f hv

end HeatCore

end Drum
end
