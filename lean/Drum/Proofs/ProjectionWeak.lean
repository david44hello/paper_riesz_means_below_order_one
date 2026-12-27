-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionPlancherel
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Weak extraction for real Hilbert spaces

Restrict to the separable closed span of the sequence. Riesz representation
and the sequential Banach–Alaoglu theorem then suffice, with no assumption
on the separability of the ambient space. -/

section Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WeakLimit (f : ℕ → E) (x : E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (f n)) atTop (𝓝 (L x))

theorem WeakLimit.of_strong {f : ℕ → E} {x : E} (h : Tendsto f atTop (𝓝 x)) :
    WeakLimit f x := fun L => (L.continuous.tendsto _).comp h

theorem WeakLimit.complex {f : ℕ → E} {x : E} (h : WeakLimit f x) (L : E →L[ℝ] ℂ) :
    Tendsto (fun n => L (f n)) atTop (𝓝 (L x)) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (h (Complex.reCLM.comp L))
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp (h (Complex.imCLM.comp L))
  simpa [Function.comp_def, Complex.re_add_im] using
    hr.add (hi.mul (tendsto_const_nhds (x := Complex.I)))

theorem WeakLimit.lower {f : ℕ → E} {x : E} (h : WeakLimit f x)
    {b : ℕ → ℝ} {c : ℝ} (hb : ∀ n, ‖f n‖ ^ 2 ≤ b n) (ht : Tendsto b atTop (𝓝 c)) :
    ‖x‖ ^ 2 ≤ c := by
  have he : Tendsto (fun n => ⟪x, f n⟫) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using h (innerSL ℝ x)
  have h0 := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul he)).add ht
  have h1 : 0 ≤ ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + c := by
    apply ge_of_tendsto h0
    refine Eventually.of_forall fun n => ?_
    have hn := sq_nonneg ‖x - f n‖
    rw [norm_sub_sq_real] at hn
    linarith [hb n]
  linarith

theorem weakSubseqSep [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (f : ℕ → E) (R : ℝ) (h : ∀ n, ‖f n‖ ≤ R) :
    ∃ x : E, ∃ a : ℕ → ℕ, StrictMono a ∧ WeakLimit (f ∘ a) x := by
  let T := InnerProductSpace.toDual ℝ E
  let g := fun n => StrongDual.toWeakDual (T (f n))
  have hg : ∀ n, g n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ E) R := by
    intro n
    change T (f n) ∈ Metric.closedBall (0 : StrongDual ℝ E) R
    rw [Metric.mem_closedBall, dist_zero_right, T.norm_map]
    exact h n
  obtain ⟨y, _, a, ha, hl⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 R).subseq_of_frequently_in
    (x := g) (Eventually.of_forall hg).frequently
  obtain ⟨x, hx⟩ := T.surjective (WeakDual.toStrongDual y)
  refine ⟨x, a, ha, ?_⟩
  intro L
  obtain ⟨z, rfl⟩ := T.surjective L
  have h' := (WeakDual.tendsto_iff_forall_eval_tendsto.mp hl) z
  change Tendsto (fun n => T (f (a n)) z) atTop (𝓝 (WeakDual.toStrongDual y z)) at h'
  rw [← hx] at h'
  change Tendsto (fun n => ⟪z, f (a n)⟫) atTop (𝓝 ⟪z,x⟫)
  simpa only [T, InnerProductSpace.toDual_apply_apply, real_inner_comm z] using h'

theorem weakSubseq [CompleteSpace E] (f : ℕ → E) (R : ℝ) (h : ∀ n, ‖f n‖ ≤ R) :
    ∃ x : E, ∃ a : ℕ → ℕ, StrictMono a ∧ WeakLimit (f ∘ a) x := by
  let M := Submodule.span ℝ (range f)
  let N := M.topologicalClosure
  have hs : TopologicalSpace.IsSeparable (M : Set E) :=
    (Set.countable_range f).isSeparable.span
  have hsep : TopologicalSpace.SeparableSpace N := hs.closure.separableSpace
  let g : ℕ → N := fun n => ⟨f n, subset_closure (show f n ∈ M from
    Submodule.subset_span (Set.mem_range_self n))⟩
  have hc : CompleteSpace N := M.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨x, a, ha, hl⟩ := weakSubseqSep g R h
  exact ⟨x, a, ha, fun L => hl (L.comp N.subtypeL)⟩

end Weak

end Projection

end Drum
end
