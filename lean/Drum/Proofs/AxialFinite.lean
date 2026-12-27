-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialAdvance

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Prefix sums for the sequence of cells. -/
def pref {n : ℕ} (f : Fin n → ℝ) (i : Fin (n+1)) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), f j

theorem pref_last {n : ℕ} (f : Fin n → ℝ) :
    pref f (Fin.last n) = ∑ j, f j := by simp [pref]

theorem pref_step {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    pref f i.succ = pref f i.castSucc + f i := by
  have he : (Finset.univ.filter (fun j : Fin n => j.val < i.succ.val)) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.castSucc.val)) := by
    ext j; simp [Fin.ext_iff];omega
  unfold pref
  rw [he,Finset.sum_insert (by simp),add_comm]

/-- Discrete phase estimate. The Schur complement controls the angle of
one displacement. Splitting each cell in a basis orthogonal for its
two forms gives the simultaneous bound for arbitrary changes of section. -/
theorem finite_phase : FinitePhase := by
  intro V H Y _ _ _ _ _ _ _ n h hh D hs hp X hx Z₀ Z₁ a b ha hb x w h0 hn hmem hneg
  let f := fun v (i : Fin n) => action h D (Z₀ i) (Z₁ i) (x i.castSucc v) (x i.succ v) (w i v)
  let g := fun i => h*(a i + b i)
  have hc (k : Fin (n+1)) : Covered D (x k) (fun v => pref (f v) k) (pref g k) := by
    induction k using Fin.induction with
    | zero =>
      rw [h0]
      exact ⟨0,0,Path.zero,fun _ => by simp [pref],by simp [pref]⟩
    | succ i ih =>
      simp_rw [pref_step]
      have hi := hx i
      exact advance hs hp ih (X i) (Z₀ i) (Z₁ i) hh (ha i) (hb i) (x i.succ) (w i) (hmem i)
  have hall := hc (Fin.last n)
  simp only [hn,pref_last] at hall
  obtain ⟨q,C,hpath,hq,hC⟩ := hall
  exact (hpath.estimate hs hp (fun v hv => (hq v).trans_lt (hneg v hv))).trans hC

end Flow

end Axial
end Drum
end
