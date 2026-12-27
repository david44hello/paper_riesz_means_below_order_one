-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Represent the doubled-time trace by the square integral on the ambient product.
module
public import HeatDomain.FiniteVolume
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}
open Set
/-- The kernel as a function on the ambient product. -/
def kernelPair (U : Set (Space d)) (t : ℝ) :
    Space d × Space d → ℝ :=
  fun w => kernel U t w.1 w.2

theorem stage_measurable_pair (U : Set (Space d)) (ht : 0 < t) :
    Measurable (fun w : Space d × Space d => stage U t w.1 w.2) := by
  by_cases h : RegularData U
  · have hc := (contMDiffOn_domainHeatKernel (𝓡 d) h.rank h.opens
      h.nonempty h.compact).continuousOn
    have hp : ContinuousOn
        (fun w : Space d × Space d => stage U t w.1 w.2)
        (U ×ˢ U) := by
      simp_rw [stage_eq h]
      exact hc.comp (f := fun w : Space d × Space d => (w, t))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hw => ⟨hw, ht⟩)
    classical
    have he : (U ×ˢ U).piecewise (fun w => stage U t w.1 w.2) 0 =
        fun w => stage U t w.1 w.2 := by
      funext w
      by_cases hw : w ∈ U ×ˢ U
      · simp [hw]
      rw [Set.piecewise_eq_of_notMem _ _ _ hw, Pi.zero_apply,
        stage_supported (fun h' => hw ⟨h'.1, h'.2.1⟩)]
    rw [← he]
    exact hp.measurable_piecewise continuous_zero.continuousOn
      (h.isOpen.measurableSet.prod h.isOpen.measurableSet)
  simp_rw [stage_zero h]
  exact measurable_const

theorem measurable_kernelPair (ho : IsOpen U) (ht : 0 < t) :
    Measurable (kernelPair U t) :=
  measurable_of_tendsto_metrizable
    (fun n => stage_measurable_pair (sectionAt U n) ht)
    (tendsto_pi_nhds.mpr fun w => tendsto_kernel ho t w.1 w.2)

theorem kernelPair_support (U : Set (Space d)) (t : ℝ) :
    Function.support (kernelPair U t) ⊆ U ×ˢ U := by
  intro w hw
  change kernel U t w.1 w.2 ≠ 0 at hw
  by_contra hn
  exact hw (kernel_supported (fun h => hn ⟨h.1, h.2.1⟩))

theorem integrable_kernelPair (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Integrable (kernelPair U t) := by
  have hvol : volume (U ×ˢ U) ≠ ⊤ := by
    change (volume.prod volume) (U ×ˢ U) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hv hv
  refine (integrableOn_iff_integrable_of_support_subset
    (kernelPair_support U t)).mp ?_
  refine (integrableOn_const
    (C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) hvol).mono'
    (measurable_kernelPair ho ht).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  change ‖kernel U t w.1 w.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _ _)]
  exact kernel_le_peak U ht w.1 w.2

theorem integrable_kernelPair_sq (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Integrable (fun w => kernelPair U t w ^ 2) := by
  let C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  have hi := integrable_kernelPair ho hv ht
  simp_rw [sq]
  refine (hi.mul_const C).mono'
    (hi.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hn : 0 ≤ kernelPair U t w := kernel_nonneg U t w.1 w.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn hn)]
  exact mul_le_mul_of_nonneg_left (kernel_le_peak U ht w.1 w.2) hn

theorem integral_kernel_sq_right (ho : IsOpen U) (ht : 0 < t)
    (x : Space d) :
    (∫ y, kernel U t x y ^ 2) = kernel U (2 * t) x x := by
  rw [two_mul, kernel_compose ho ht ht,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by
        rw [kernel_supported (fun h => hy h.2.1), zero_mul])]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [sq, kernel_symm U t y x]

theorem integral_kernelPair_sq (hd : 1 ≤ d) (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    (∫ w, kernelPair U t w ^ 2) = heatTrace U (2 * t) := by
  have hi : Integrable (fun w => kernelPair U t w ^ 2)
      (volume.prod volume) :=
    integrable_kernelPair_sq ho hv ht
  rw [heatTrace_eq_integral hd ho hv (mul_pos zero_lt_two ht),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => kernel_supported (fun h => hx h.1))]
  refine (integral_prod _ hi).trans ?_
  exact integral_congr_ae
    (Eventually.of_forall fun x => integral_kernel_sq_right ho ht x)

theorem tendsto_integral_stage_pair (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Tendsto
      (fun n => ∫ w : Space d × Space d,
        stage (sectionAt U n) t w.1 w.2)
      atTop (𝓝 (∫ w, kernelPair U t w)) := by
  refine tendsto_integral_of_dominated_convergence (kernelPair U t)
    (fun n =>
      (stage_measurable_pair (sectionAt U n) ht).aestronglyMeasurable)
    (integrable_kernelPair ho hv ht)
    (fun n => Eventually.of_forall fun w => ?_)
    (Eventually.of_forall fun w => tendsto_kernel ho t w.1 w.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (stage_nonneg _ _ _ _)]
  exact stage_le_kernel U t w.1 w.2 n

theorem tendsto_integral_kernelPair (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Tendsto
      (fun n => ∫ w, kernelPair (sectionAt U n) t w)
      atTop (𝓝 (∫ w, kernelPair U t w)) := by
  have he (n : ℕ) : kernelPair (sectionAt U n) t =
      fun w : Space d × Space d => stage (sectionAt U n) t w.1 w.2 :=
    funext fun w =>
      kernel_of_bounded (section_open ho n) (section_bounded U n)
        t w.1 w.2
  simp_rw [he]
  exact tendsto_integral_stage_pair ho hv ht

theorem setIntegral_kernelPair_eq_integral
    (U : Set (Space d)) (t : ℝ) :
    (∫ w in U ×ˢ U, kernelPair U t w) =
      ∫ w, kernelPair U t w := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => ?_)
  change kernel U t w.1 w.2 = 0
  exact kernel_supported (fun h => hw ⟨h.1, h.2.1⟩)

theorem tendsto_setIntegral_kernelPair (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Tendsto
      (fun n => ∫ w in sectionAt U n ×ˢ sectionAt U n,
        kernelPair (sectionAt U n) t w)
      atTop (𝓝 (∫ w, kernelPair U t w)) := by
  simp_rw [setIntegral_kernelPair_eq_integral]
  exact tendsto_integral_kernelPair ho hv ht

end HeatDomain
