-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Discharge both constant-vector and moving-kernel inputs in positive dimension.
module
public import Drum.Proofs.MovingHeat
public import HeatDomain.Resolution

public section
open MeasureTheory
open scoped ENNReal
namespace Drum.Moving
variable {d : ℕ}

theorem sharedResolution (hd : 1 ≤ d) : Resolution d := by
  intro U hU
  exact HeatDomain.exists_resolution hd hU.1 (MeasureTheory.nonempty_of_measure_ne_zero
    hU.2.1.ne') hU.2.2.ne

theorem sharedKernelData (hd : 1 ≤ d) {U : Set (Euc d)} (hu : IsFiniteVolOpen U)
    {t : ℝ} (ht : 0 < t) : KernelData U t (HeatDomain.kernelPair U t) := by
  have hne := MeasureTheory.nonempty_of_measure_ne_zero hu.2.1.ne'
  exact ⟨HeatDomain.integrable_kernelPair hu.1 hu.2.2.ne ht,
    HeatDomain.integrable_kernelPair_sq hu.1 hu.2.2.ne ht,
    HeatDomain.heat_content hd hu.1 hne hu.2.2.ne ht,
    (HeatDomain.integral_kernelPair_sq hd hu.1 hu.2.2.ne ht).symm⟩

theorem sharedKernelLaw (hd : 1 ≤ d) : KernelLaw d := by
  intro S U hS hU hUS t ht
  refine ⟨_, _, sharedKernelData hd hS ht, sharedKernelData hd hU ht, ?_⟩
  intro w
  refine ⟨HeatDomain.kernel_nonneg U t w.1 w.2,
    HeatDomain.kernel_mono hS.1 hUS t w.1 w.2, ?_⟩
  have h := HeatDomain.kernel_le_peak S ht w.1 w.2
  rw [neg_div, Real.rpow_neg (by positivity)] at h
  exact h

end Drum.Moving
