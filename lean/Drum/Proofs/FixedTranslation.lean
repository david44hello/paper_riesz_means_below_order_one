-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedGap
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Directional difference quotients and the BV translation formula -/

theorem translate_integral (hU : IsOpen U) (q : Euc d) (f : Euc d → ℝ) :
    (∫ x in translateSet U q, f x) = ∫ x in U, f (x + q) := by
  rw [← integral_indicator (translate_open hU q).measurableSet,
    ← integral_indicator hU.measurableSet, ← integral_add_right_eq_self _ q]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Set.indicator, translateSet]

theorem integral_probe_deriv (hU : IsFiniteVolOpen U) (f : Probe d) (z : Euc d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in U, f.val (x + s • z))
      (∫ x in U, fderiv ℝ f.val (x + t • z) z) t := by
  have hf := f.property.1
  have hc := hf.1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hf.2.fderiv ℝ).exists_bound_of_continuous hc
  let F (s : ℝ) (x : Euc d) := f.val (x + s • z)
  let G (s : ℝ) (x : Euc d) := fderiv ℝ f.val (x + s • z) z
  have hF (s) : Continuous (F s) := hf.1.continuous.comp (continuous_id.add continuous_const)
  have hG (s) : Continuous (G s) :=
    (hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  have hi : IntegrableOn (F t) U := by
    refine (integrableOn_const hU.2.2.ne (C := (1 : ℝ))).mono' (hF t).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact f.property.2 _
  have hd (x : Euc d) (s : ℝ) : HasDerivAt (fun a : ℝ => F a x) (G s x) s := by
    have hh : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_add x
    exact (hf.diff _).hasFDerivAt.comp_hasDerivAt s hh
  have hb (x : Euc d) (s : ℝ) : ‖G s x‖ ≤ C * ‖z‖ :=
    ((fderiv ℝ f.val (x + s • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg z))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C * ‖z‖) (x₀ := t) (s := univ) (μ := volume.restrict U) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hi
    (hG t).aestronglyMeasurable (Eventually.of_forall fun x s _ => hb x s)
    (integrableOn_const hU.2.2.ne) (Eventually.of_forall fun x s _ => hd x s)).2

theorem translated_deriv_le (hv : variation U < ⊤) (f : Probe d) (q z : Euc d) :
    (∫ x in U, fderiv ℝ f.val (x + q) z) ≤ directional U z := by
  let g (x) := f.val (x + q)
  have hg : Test g :=
    ⟨f.property.1.1.comp (contDiff_id.add (contDiff_const (c := q))),
      f.property.1.2.comp_homeomorph (Homeomorph.addRight q)⟩
  have h := le_directional hv z ⟨g, hg, fun _ => f.property.2 _⟩
  rw [moment_dot _ hg] at h
  have he (x : Euc d) : fderiv ℝ g x z = fderiv ℝ f.val (x + q) z := by
    have ha : HasFDerivAt (fun y : Euc d => y + q) (ContinuousLinearMap.id ℝ (Euc d)) x :=
      (hasFDerivAt_id x).add_const q
    have hb := (f.property.1.diff _).hasFDerivAt.comp x ha
    unfold g
    rw [show fderiv ℝ (fun y => f.val (y + q)) x = _ from hb.fderiv]
    rfl
  simpa only [he] using h

/-- Segment bound with the exact directional variation. -/
theorem shiftGap_upper (hU : IsFiniteVolOpen U) (hv : variation U < ⊤)
    (z : Euc d) {r : ℝ} (hr : 0 < r) :
    shiftGap U (r • z) / r ≤ directional U z := by
  rw [div_le_iff₀ hr, shiftGap_eq hU]
  apply fluctuation_upper (translate_finite hU _) hU
  intro f
  rw [translate_integral hU.1]
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (show Continuous (fun s : ℝ => ∫ x in U, f.val (x + s • z)) from
      continuous_iff_continuousAt.mpr (fun s => (integral_probe_deriv hU f z s).continuousAt)).continuousOn
    (fun s _ => integral_probe_deriv hU f z s)
  simp only [zero_smul, add_zero, sub_zero] at ht
  rw [← div_le_iff₀ hr, ← ht]
  exact translated_deriv_le hv f _ _

theorem probe_quotient_limit (hU : IsFiniteVolOpen U) (f : Probe d) (z : Euc d) :
    Tendsto (fun r : ℝ => ((∫ x in translateSet U (r • z), f.val x) - ∫ x in U, f.val x) / r)
      (𝓝[>] 0) (𝓝 ⟪z, moment U f.val⟫) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp
    (integral_probe_deriv hU f z 0)).mono_left (nhdsGT_le_nhdsNE _)
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at h
  simp_rw [translate_integral hU.1, moment_dot _ f.property.1]
  exact h

theorem shiftGap_limit (hU : IsFiniteVolOpen U) (hv : variation U < ⊤) (z : Euc d) :
    Tendsto (fun r : ℝ => shiftGap U (r • z) / r) (𝓝[>] 0) (𝓝 (directional U z)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have he : ∃ f : Probe d, b < ⟪z, moment U f.val⟫ := by
      by_contra! hn
      exact hb.not_ge (directional_le hn)
    obtain ⟨f, hf⟩ := he
    filter_upwards [self_mem_nhdsWithin, (probe_quotient_limit hU f z).eventually (lt_mem_nhds hf)]
      with r hr h
    rw [shiftGap_eq hU]
    exact lt_of_lt_of_le h (div_le_div_of_nonneg_right
      (fluctuation_le (translate_finite hU _) hU f) (le_of_lt hr))
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact lt_of_le_of_lt (shiftGap_upper hU hv z hr) hb

/-- Averaging the directional difference quotients, with an integrable
bound independent of r. This uses the same ball and beta as translation. -/
theorem translation_limit (hd : 0 < d) (hU : IsFiniteVolOpen U) (hv : variation U < ⊤) :
    Tendsto (translation U) (𝓝[>] 0) (𝓝 (variation U).toReal) := by
  have hlim : Tendsto (fun r : ℝ => ∫ z in ball d, shiftGap U (r • z) / r) (𝓝[>] 0)
      (𝓝 (∫ z in ball d, directional U z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (directional U)
      (Eventually.of_forall fun r => ?_) ?_ (int_ball (directional_continuous hv))
      (Eventually.of_forall (shiftGap_limit hU hv))
    · have hm : Measurable (fun z : Euc d => r • z) := by fun_prop
      have hf : Measurable (fun z : Euc d => shiftGap U (r • z) / r) :=
        ((measurable_shiftGap hU.1).comp hm).div_const r
      exact hf.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (show 0 ≤ shiftGap U (r • z) from ENNReal.toReal_nonneg) (le_of_lt hr))]
      exact shiftGap_upper hU hv z hr
  rw [directional_integral hd hv] at hlim
  have ht := hlim.div_const (beta d)
  rw [mul_div_cancel_left₀ _ (beta_pos hd).ne'] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  rw [integral_div, ← div_mul_eq_div_div]
  rfl

end Fixed
end Drum
end
