-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SharedBarrier
public import Drum.Proofs.Semigroup
public import HeatDomain.Product

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical



def heatKernelRows : Barrier.Kernel := fun _ S t x y => HeatDomain.kernel S t x y

theorem heatRows : Barrier.Rows heatKernelRows := by
  intro d hd S hS t ht x
  have hint := HeatDomain.kernel_integrable hS.1 ht x
  refine ⟨⟨?_, fun y hy => HeatDomain.kernel_supported (fun h => hy h.2.1)⟩,
    HeatDomain.integral_kernel_sq_right hS.1 ht x⟩
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  let M := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  refine (hint.mul_const M).mono' (hint.aestronglyMeasurable.norm.pow 2) ?_
  refine ae_of_all _ fun y => ?_
  have hnn := HeatDomain.kernel_nonneg S t x y
  change ‖‖HeatDomain.kernel S t x y‖ ^ 2‖ ≤ HeatDomain.kernel S t x y * M
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn, sq]
  exact mul_le_mul_of_nonneg_left (HeatDomain.kernel_le_peak S ht x y) hnn

theorem sharedBasis (he : Barrier.EigenEvolution heatKernelRows) (hs : Barrier.InteriorSmooth) :
    Barrier.BasisLaw heatDiagonal :=
  Barrier.basis_of_evolution heatRows he hs


end Drum
end
