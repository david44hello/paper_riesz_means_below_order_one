-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialSmoothLocal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-- Interior regularity for the scalar distributional Helmholtz equation.
We choose a local representative at each point, use continuity to prove
agreement on overlaps, and pass to a countable subcover only for the a.e.
statement. The values on the complement are left unchanged. -/
theorem WeakHelmholtz.smooth_rep {f : Euc d → ℝ} {a : ℝ}
    (he : WeakHelmholtz U a f) (hU : IsOpen U) (hf : LocallyIntegrable f volume) :
    ∃ g : Euc d → ℝ, f =ᵐ[volume] g ∧ EqOn g f Uᶜ ∧ ContDiffOn ℝ ∞ g U := by
  choose O u ho hx hsub hs hae using fun x : U =>
    Interior.local_smooth hU hf he x.property
  let g (y : Euc d) : ℝ := if h : y ∈ U then u ⟨y,h⟩ y else f y
  have hglue (x : U) : EqOn g (u x) (O x) := by
    intro y hy
    have hu := hsub x hy
    let z : U := ⟨y,hu⟩
    have h₁ : f =ᵐ[volume.restrict (O z ∩ O x)] u z :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae z)
    have h₂ : f =ᵐ[volume.restrict (O z ∩ O x)] u x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae x)
    have hh := Measure.eqOn_open_of_ae_eq (h₁.symm.trans h₂) ((ho z).inter (ho x))
      (hs z).continuous.continuousOn (hs x).continuous.continuousOn
    rw [show g y = u z y from dite_eq_left hu]
    exact hh ⟨hx z, hy⟩
  have hoff : EqOn g f Uᶜ := fun _ hy => dite_eq_right hy
  refine ⟨g, ?_, hoff, ?_⟩
  · have hcover : ⋃ x, O x = U := by
      refine Subset.antisymm (iUnion_subset hsub) fun y hy => ?_
      exact mem_iUnion.mpr ⟨⟨y,hy⟩, hx ⟨y,hy⟩⟩
    obtain ⟨T,hT,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable O ho
    have hin : f =ᵐ[volume.restrict U] g := by
      rw [← hcover, ← hcov, ae_eq_restrict_biUnion_iff O hT]
      intro x _
      exact (hae x).trans (ae_restrict_of_forall_mem (ho x).measurableSet
        (fun y hy => (hglue x hy).symm))
    filter_upwards [ae_imp_of_ae_restrict hin] with y hy
    by_cases h : y ∈ U
    · exact hy h
    · exact (hoff h).symm
  · intro y hy
    let x : U := ⟨y,hy⟩
    have hloc : g =ᶠ[𝓝 y] u x := by
      filter_upwards [(ho x).mem_nhds (hx x)] with z hz
      exact hglue x hz
    exact ((hs x).contDiffAt.congr_of_eventuallyEq hloc).contDiffWithinAt

/-- Replacing an L² representative a.e. preserves the original sequence
witnessing membership in the form closure. -/
theorem Represents.congr_ae {z : H d} {f g : Euc d → ℝ}
    (hf : Represents U z f) (he : f =ᵐ[volume] g) : Represents U z g := by
  obtain ⟨v,F,hF,hv,ht⟩ := hf
  exact ⟨v,F,hF.trans he,hv,ht⟩

/-- Keep the same modes in form space and choose smooth real representatives
in their very same L² classes, retaining exact zero extension. -/
theorem RealModes.smooth_rep {b : ℕ → H d} {φ : ℕ → Euc d → ℝ}
    (hm : RealModes U b φ) (hU : IsOpen U) :
    ∃ ψ : ℕ → Euc d → ℝ, RealModes U b ψ ∧ (∀ i, φ i =ᵐ[volume] ψ i) ∧
      ∀ i, ContDiffOn ℝ ∞ (ψ i) U := by
  choose ψ hae hoff hs using fun i => (hm.distributional i).smooth_rep hU
    ((hm.rep i).lp.locallyIntegrable one_le_two)
  exact ⟨ψ, ⟨hm.toModes, fun i => (hm.rep i).congr_ae (hae i),
    fun i x hx => (hoff i hx).trans (hm.off i x hx)⟩, hae, hs⟩

/-- Smooth real Dirichlet modes, with all the original weak-mode data. -/
theorem makeSmoothRealModes (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) :
    ∃ (b : ℕ → H d) (φ : ℕ → Euc d → ℝ), RealModes U b φ ∧
      ∀ i, ContDiffOn ℝ ∞ (φ i) U := by
  obtain ⟨b,_,hm⟩ := makeRealModes hd hU
  obtain ⟨φ,hφ,_,hs⟩ := hm.smooth_rep hU.1
  exact ⟨b,φ,hφ,hs⟩

end UpperTrial

end Drum
end
