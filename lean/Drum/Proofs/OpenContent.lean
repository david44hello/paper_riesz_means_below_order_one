-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SharedHeat

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving

/-- Cauchy–Schwarz against the constant one on a set of finite measure. -/
private theorem integral_le_of_finite_measure_support {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {f : α → ℝ}
    (hf : MemLp f 2 μ) (hn : ∀ x, 0 ≤ f x) (hz : ∀ x ∉ s, f x = 0) :
    (∫ x, f x ∂μ) ≤ Real.sqrt (μ.real s) * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have h1 : MemLp (fun _ => (1 : ℝ)) 2 (μ.restrict s) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr
      (integrableOn_const hs)
  have h1n : 0 ≤ᵐ[μ.restrict s] (fun _ => (1 : ℝ)) := Eventually.of_forall fun _ => zero_le_one
  have hfn : 0 ≤ᵐ[μ.restrict s] f := Eventually.of_forall hn
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two h1n hfn
    (by simpa using h1) (by simpa using hf.restrict s)
  have hc : (∫ x in s, f x ∂μ) ≤
      Real.sqrt (μ.real s) * Real.sqrt (∫ x in s, f x ^ 2 ∂μ) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow, one_mul, one_pow, setIntegral_const,
      smul_eq_mul, mul_one] using h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (setIntegral_le_integral hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)))
    (Real.sqrt_nonneg _))

/-- For nested domains the trace difference at twice the time controls the
square integral of the kernel difference, hence also the heat content. -/
private theorem content_dist_le_trace {d : ℕ} (hd : 1 ≤ d) {U V : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) (hsub : V ⊆ U)
    {t : ℝ} (ht : 0 < t) :
    dist (vol V - contentLoss V t) (vol U - contentLoss U t) ≤
      vol U * Real.sqrt (heatTrace U (2*t) - heatTrace V (2*t)) := by
  let p := HeatDomain.kernelPair U t
  let q := HeatDomain.kernelPair V t
  obtain ⟨hp, hp2, hpc, hpt⟩ := sharedKernelData hd hU ht
  obtain ⟨hq, hq2, hqc, hqt⟩ := sharedKernelData hd hV ht
  have hq0 (w) : 0 ≤ q w := HeatDomain.kernel_nonneg V t w.1 w.2
  have hdiff (w) : 0 ≤ p w - q w :=
    sub_nonneg.mpr (HeatDomain.kernel_mono hU.1 hsub t w.1 w.2)
  have hz (w) (hw : w ∉ U ×ˢ U) : p w - q w = 0 := by
    have he : p w = 0 := by
      by_contra hne
      exact hw (HeatDomain.kernelPair_support U t hne)
    exact le_antisymm (sub_nonpos.mpr (he.le.trans (hq0 w))) (hdiff w)
  have hf : MemLp (fun w => p w - q w) 2 :=
    ((memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr hp2).sub
      ((memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr hq2)
  have hsq : (∫ w, (p w - q w) ^ 2) ≤ heatTrace U (2*t) - heatTrace V (2*t) := by
    rw [hpt, hqt, ← integral_sub hp2 hq2]
    refine integral_mono hf.integrable_sq (hp2.sub hq2) fun w => ?_
    change (p w - q w) ^ 2 ≤ p w ^ 2 - q w ^ 2
    nlinarith only [mul_nonneg (hq0 w) (hdiff w)]
  have hv : volume (U ×ˢ U) = volume U * volume U := by
    change (volume.prod volume) (U ×ˢ U) = _
    rw [Measure.prod_prod]
  have hfin : volume (U ×ˢ U) ≠ ⊤ := hv ▸ ENNReal.mul_ne_top hU.2.2.ne hU.2.2.ne
  have hc := integral_le_of_finite_measure_support hfin hf hdiff hz
  rw [Measure.real, hv, ENNReal.toReal_mul, ← sq, Real.sqrt_sq ENNReal.toReal_nonneg] at hc
  rw [Real.dist_eq, abs_sub_comm, hpc, hqc, ← integral_sub hp hq,
    abs_of_nonneg (integral_nonneg hdiff)]
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) ENNReal.toReal_nonneg)

/-- Convergence of the doubled-time traces along an open exhaustion implies
convergence of the heat contents at the original time. -/
theorem content_open_exhaust {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)}
    {V : ℕ → Set (Euc d)} (hU : IsFiniteVolOpen U) (hV : ∀ n, IsFiniteVolOpen (V n))
    (hm : Monotone V) (hu : ⋃ n, V n = U) {t : ℝ} (ht : 0 < t)
    (htrace : Tendsto (fun n => heatTrace (V n) (2*t)) atTop (𝓝 (heatTrace U (2*t)))) :
    Tendsto (fun n => vol (V n) - contentLoss (V n) t) atTop (𝓝 (vol U - contentLoss U t)) := by
  -- Once trace convergence is known, only the individual inclusions are needed.
  have _ := hm
  have hsub (n : ℕ) : V n ⊆ U := (subset_iUnion V n).trans_eq hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => content_dist_le_trace (by omega) hU (hV n) (hsub n) ht) ?_
  simpa only [sub_self, Real.sqrt_zero, mul_zero] using
    (htrace.const_sub (heatTrace U (2*t))).sqrt.const_mul (vol U)

end Moving

end Drum
end
