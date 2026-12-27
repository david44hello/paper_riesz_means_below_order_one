-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Extension
public import Drum.Proofs.Interior
public import Drum.Proofs.UpperTrialComplete

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Barrier
open UpperTrial Projection

abbrev Kernel := ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → Euc d → ℝ

def diagKernel (K : Kernel) (d : ℕ) (S : Set (Euc d)) (t : ℝ) (x : Euc d) : ℝ :=
  K d S t x x

/-- The semigroup at twice the time has diagonal equal to the squared
norm of its row. Zero extension is understood on the whole ambient space. -/
def Rows (K : Kernel) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (Euc d), IsFiniteVolOpen S →
  ∀ t : ℝ, 0 < t → ∀ x, OnSet S (K d S t x) ∧ mass (K d S t x) = K d S (2 * t) x x

/-- Classical action of the Dirichlet heat semigroup on a smooth
representative of one weak eigenfunction, with value zero off S. -/
def EigenEvolution (K : Kernel) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {S : Set (Euc d)}, IsFiniteVolOpen S →
  ∀ (z : H d) (v : Euc d → ℝ) (r : ℝ), Represents S z v →
  (∀ x ∉ S, v x = 0) → ContDiffOn ℝ ∞ v S →
  (∀ y ∈ form S, ⟪z, y⟫ = (1 + r) * ⟪Projection.low z, Projection.low y⟫) →
  ∀ t : ℝ, 0 < t → ∀ x, l2Inner v (K d S t x) = Real.exp (-t * r) * v x

def InteriorSmooth : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {S : Set (Euc d)}, IsFiniteVolOpen S →
    ∃ b v, RealModes S b v ∧ ∀ j, ContDiffOn ℝ ∞ (v j) S

theorem basis_of_evolution {K : Kernel} (hrow : Rows K)
    (he : EigenEvolution K) (hs : InteriorSmooth) : BasisLaw (diagKernel K) := by
  intro d hd S hS
  have hd' : 1 ≤ d := by omega
  obtain ⟨b,v,hm,hv⟩ := hs hd hS
  have hX : ObstacleTrial.Expansion S v := hm.expansion hd' hS
  refine ⟨v,hX,fun i => ⟨(hm.rep i).lp,hm.off i⟩,
    fun _ hf => hm.complete hd' hS hf.1 hf.2,?_,interior_of_expansion hd hS hX hv⟩
  intro t ht x
  obtain ⟨hr,hdg⟩ := hrow d hd S hS (t/2) (half_pos ht) x
  have h := hm.complete hd' hS hr.1 hr.2
  rw [hdg, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  refine h.congr_fun fun j => ?_
  rw [he hd hS (b j) (v j) (dirichletEig0 S j) (hm.rep j) (hm.off j) (hv j)
    (spectral hm.toModes j).2 _ (half_pos ht) x, mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf

end Barrier

end Drum
end
