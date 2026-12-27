-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingWindow
public import Drum.Proofs.MovingGeometry

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-- Definitionally the statement of LocalRanks.SharpEnlargement. The
selected enlargement does not depend on the parameter window. -/
def WindowEnlargement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (U i)) →
    Flat U → ∃ S : ℕ → Set (Euc d),
      (∀ i, IsFiniteVolOpen (S i) ∧ U i ⊆ S i) ∧
      ∀ a B δ η : ℝ, 0 < a → a ≤ B → 0 < δ → 0 < η →
        ∀ᶠ i in atTop, ∀ E ∈ Set.Icc a B, ∀ σ ∈ Set.Icc δ 1, relative (U i) (S i) η σ E

theorem sharpEnlargement_trace (hj : HeatTraceComparison) (hb : SignedBound)
    (hw : ∀ d, 2 ≤ d → ∀ t : ℝ, 0 < t → Nonempty (PathData d .trace t))
    (hp : ∀ d, 2 ≤ d → SmoothedProfiles d) :
    WindowEnlargement := by
  intro d hd U hU hf
  let O i := smoothSet (U i) 0
  let S i := U i ∪ O i
  obtain ⟨hO,hv⟩ := hp d hd U hU hf (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
  have h1 (i : ℕ) : U i ⊆ S i := subset_union_left
  have h2 (i : ℕ) : O i ⊆ S i := subset_union_right
  have hS (i : ℕ) : IsFiniteVolOpen (S i) :=
    ⟨(hU i).1.union (hO.1 i).1, (hU i).2.1.trans_le (measure_mono (h1 i)),
      measure_union_lt_top (hU i).2.2 (hO.1 i).2⟩
  have hv' : Limit (scale U) (fun i => vol (S i \ U i)) 0 := by
    have he (i : ℕ) : S i \ U i = O i \ U i := by unfold S; ext; simp
    simp_rw [he]
    exact hv.1
  refine ⟨S,fun i => ⟨hS i,h1 i⟩,?_⟩
  intro a B δ η ha _ hδ hη
  refine compact_windows hb hj (by omega) hS (scale_pos hf) (vol_difference hU hS h1 hv')
    ?_ ha hδ hη
  intro t ht
  obtain ⟨P⟩ := hw d hd t ht
  exact heat_from_sweep P hO (scale_pos hf) hS (close_superset hU hf hS h1 h2 hv' hv) h2

theorem sharpEnlargement (hj : HeatTraceComparison) (hb : SignedBound)
    (hw : ∀ d, 2 ≤ d → PathLaws d) (hp : ∀ d, 2 ≤ d → SmoothedProfiles d) :
    WindowEnlargement :=
  sharpEnlargement_trace hj hb (fun d h => hw d h .trace (by simp)) hp

end Moving
end Drum
end
