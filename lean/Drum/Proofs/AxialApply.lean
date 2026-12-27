-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialModel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

theorem compact_of_mem {S : Set (Euc d)} {u : Euc d → ℝ}
    (hu : u ∈ testFunctions S) : compactTest u :=
  ⟨hu.1,hu.2.1,subset_univ _⟩

theorem local_q (W : Multipliers d H) {u v : Plane d → ℝ} (hu : compactTest u)
    (hv : compactTest v) (h : ℝ) :
    ‖W.lift v-W.lift u‖^2/h -
      h*(‖W.L.F (mid (W.lift u) (W.lift v))‖^2-W.L.high (mid (W.lift u) (W.lift v))) =
        localQ h u v := by
  have hm : compactTest (mean u v) := (testFunctions _).smul_mem _ ((testFunctions _).add_mem hu hv)
  have hd : compactTest (v-u) := (testFunctions _).sub_mem hv hu
  rw [← map_sub, W.norm _ hd, ← lift_mean,W.symbol _ hm]
  rfl

theorem grid_count (fin : FinitePhase) {h : ℝ} (hh : 0 < h)
    (W : Multipliers d H) {S : Fin n → Set (Plane d)} (A : ∀ i, Realizes W (S i))
    (y : Fin (n+1) → V →ₗ[ℝ] (Plane d → ℝ))
    (hy : ∀ v, y 0 v = 0) (hy' : ∀ v, y (Fin.last n) v = 0)
    (hs : ∀ (i : Fin n) v, y i.castSucc v ∈ testFunctions (S i) ∧ y i.succ v ∈ testFunctions (S i))
    (hq : ∀ v : V, v ≠ 0 → (∑ i : Fin n, localQ h (y i.castSucc v) (y i.succ v)) < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * density d (S i) := by
  let x := fun i => W.lift.comp (y i)
  let g : Grid V H h (fun i => (A i).J) := {
    x := x
    first := by ext v; simp [x,hy]
    last := by ext v; simp [x,hy']
    supp := fun i v => ⟨(A i).support _ (hs i v).1,(A i).support _ (hs i v).2⟩
    D := W.D
    N := W.N
    exterior := fun i k f hf => by
      let u := fun j => mean (y i.castSucc (f j)) (y i.succ (f j))
      have hm (j) : compactTest (u j) := compact_of_mem
        ((testFunctions (S i)).smul_mem (1/2:ℝ)
          ((testFunctions (S i)).add_mem (hs i (f j)).1 (hs i (f j)).2))
      have hs' : Short (fun j => W.N (W.lift (u j))) := by
        simp only [u,lift_mean]
        exact hf
      have h := (A i).exterior k u hm hs'
      simp only [u,lift_mean] at h
      exact h
    high_eq := fun i v => by
      have hmem := (testFunctions _).smul_mem (1/2:ℝ)
        ((testFunctions _).add_mem (hs i v).1 (hs i v).2)
      have hm : compactTest (mean (y i.castSucc v) (y i.succ v)) := compact_of_mem hmem
      simpa only [lift_mean, x, LinearMap.comp_apply] using W.high _ hm
    quarter := fun i v => quarter_diff W _ _ (compact_of_mem (hs i v).1) (compact_of_mem (hs i v).2)

  }
  have hn : ∀ v : V, v ≠ 0 → g.q v < 0 := by
    intro v hv
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) (hq v hv)
    exact local_q W (compact_of_mem (hs i v).1) (compact_of_mem (hs i v).2) h
  have hc := g.count fin hh hn
  simp_rw [Realizes.price] at hc
  exact hc

theorem unit_trials (fin : FinitePhase) (fs : FourierSections)
    (mesh : MeshApproximation) (av : SectionAverage) : UnitTrialBound := by
  intro d hd U ho hb e he V hdim hV hneg
  have hfd := Module.finite_of_finrank_pos hdim
  obtain ⟨R,rfl⟩ := direction hd he
  obtain ⟨m⟩ := mesh hd R U ho hb V hdim hV hneg
  obtain ⟨hi,hval⟩ := av hd R U ho hb
  obtain ⟨t,ht,hbnd⟩ := sample_all hi (fun t => density_nn hd _) m.a m.pos m.n
  obtain ⟨X,hX,hX',W,hs⟩ := fs hd
  let S := fun i => sectionAt R U (t i)
  let A (i : Fin m.n) := Classical.choice (hs (S i) (open_section R ho _) (bounded_section R hb _))
  let y := fun i : Fin (m.n+1) => (slice R (tick m.a m.h i)).comp V.subtype
  have hq := grid_count fin m.pos W (S := S) A y m.first m.last
    (fun i => m.margin i _ (ht i)) m.strict
  rw [hval] at hbnd
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [← mul_assoc]
  exact hq.trans hbnd

end Axial
end Drum
end
