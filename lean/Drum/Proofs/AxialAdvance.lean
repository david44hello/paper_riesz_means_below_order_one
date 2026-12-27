-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialCell

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Form H} {x : V →ₗ[ℝ] H} {q : V → ℝ} {C : ℝ}

/-- Orthogonal directions do not change the coordinate of any later
direction of this cell, so pay each midpoint cost at the original state. -/
theorem Path.batch {m : ℕ} (old : Path D x q C) (e : Fin m → H)
    (he : Normal D e) (δ : Fin m → V →ₗ[ℝ] ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (s : Finset (Fin m)) :
    Path D (x + ∑ i ∈ s, (δ i).smulRight (e i))
      (fun v => q v + ∑ i ∈ s, pay D x (e i) (δ i) (c i) 1 v) (C + ∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using old
  | @insert i s hi ih =>
    let y := x + ∑ j ∈ s, (δ j).smulRight (e j)
    have hcoord (v) : D (e i) (y v) = D (e i) (x v) := by
      have hz : ∑ j ∈ s, D (e i) ((δ j).smulRight (e j) v) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp [LinearMap.smulRight_apply,he i j,hij]
      unfold y
      rw [LinearMap.add_apply,LinearMap.sum_apply,map_add,map_sum,hz,add_zero]
    have heq : pay D y (e i) (δ i) (c i) 1 = pay D x (e i) (δ i) (c i) 1 := by
      funext v; simp only [pay,hcoord]
    have hp := ih.push (e i) ((he i i).trans (ite_eq_left rfl)) (δ i) (hc i)
    change Path D (move y (e i) (δ i))
        (fun v => q v + _ + pay D y (e i) (δ i) (c i) 1 v) _ at hp
    rw [heq] at hp
    simp only [Finset.sum_insert hi]
    rw [add_comm ((δ i).smulRight _),← add_assoc,add_comm (c i),← add_assoc]
    have hf (v) :
        q v + (pay D x (e i) (δ i) (c i) 1 v + ∑ j ∈ s, pay D x (e j) (δ j) (c j) 1 v) =
          q v + (∑ j ∈ s, pay D x (e j) (δ j) (c j) 1 v) + pay D x (e i) (δ i) (c i) 1 v := by
      ring
    simp_rw [hf]
    exact hp

def Covered (D : Form H) (x : V →ₗ[ℝ] H) (q : V → ℝ) (C : ℝ) : Prop :=
  ∃ g c, Path D x g c ∧ (∀ v, g v ≤ q v) ∧ c ≤ C

section Cell
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem advance (hs : Sym D) (hp : Pos D) (old : Covered D x q C)
    (X : Submodule ℝ H) [FiniteDimensional ℝ X] (Z₀ Z₁ : H →ₗ[ℝ] Y)
    {a b h : ℝ} (hh : 0 < h)
    (ha : ∀ m (f : Fin m → H), Orthonormal ℝ f → (∀ j, f j ∈ X) →
      ∑ j, D (f j) (f j) ≤ a)
    (hb : ∀ m (f : Fin m → H), Normal D f → (∀ j, f j ∈ X) →
      ∑ j, (‖Z₀ (f j)‖^2 + 3 * ‖Z₁ (f j)‖^2) ≤ b)
    (y w : V →ₗ[ℝ] H) (hx : ∀ v, x v ∈ X ∧ y v ∈ X ∧ w v ∈ X) :
    Covered D y (fun v => q v + action h D Z₀ Z₁ (x v) (y v) (w v)) (C + h*(a+b)) := by
  let dx := D.restrict X
  have hs' : Sym dx := fun u v => hs _ _
  have hp' : Pos dx := fun u hu => hp u.val (fun h => hu (Subtype.ext h))
  let A := Z₀.comp X.subtype
  let B := Z₁.comp X.subtype
  let T := diagonal (cellPair hs' hp' A B)
  let e := fun i => (T.b i).val
  let δ := fun i => (D (e i)).comp (y-x)
  let μ := fun i => h*T.val i
  have hμ (i) : 0 < μ i := mul_pos hh (mode_pos hs' hp' A B T i)
  have he : Normal D e := T.orth
  have htrace : ∑ i, T.val i ≤ a + b := by
    refine price_sum hs' hp' A B T ?_ ?_
    · intro k f hf
      exact ha _ _ (hf.comp_linearIsometry X.subtypeₗᵢ) (fun j => (f j).property)
    · intro k f hf
      exact hb _ (fun j => (f j).val) hf (fun j => (f j).property)
  obtain ⟨g,c,pp,hg,hc⟩ := old
  have path := pp.batch e he δ μ hμ Finset.univ
  have hy : x + ∑ i, (δ i).smulRight (e i) = y := by
    ext v
    let z : X := ⟨y v - x v, X.sub_mem (hx v).2.1 (hx v).1⟩
    have hz := congrArg X.subtype (T.expn z)
    rw [map_sum] at hz
    simp only [map_smul] at hz
    rw [LinearMap.add_apply,LinearMap.sum_apply]
    have hh' : ∑ i, (δ i).smulRight (e i) v = y v - x v := hz
    rw [hh']; abel
  rw [hy] at path
  refine ⟨_,_,path,fun v => add_le_add (hg v) ?_,add_le_add hc ?_⟩
  · let u : X := ⟨x v,(hx v).1⟩
    let t : X := ⟨y v,(hx v).2.1⟩
    let z : X := ⟨w v,(hx v).2.2⟩
    simp only [pay,one_mul]
    exact payment_sum hs' hp' A B T u t z hh
  · unfold μ
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left htrace hh.le

end Cell

end Flow

end Axial
end Drum
end
