-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialDiagonal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Negative (P : Pair E) (s : ℝ) (x : E) : Prop := P.A x x < s * P.B x x

namespace Diag
variable {P : Pair E} (D : Diag P)
def below (s : ℝ) : Finset (Idx E) := Finset.univ.filter (fun i => D.val i < s)
theorem mem_below {s : ℝ} {i : Idx E} : i ∈ D.below s ↔ D.val i < s := by simp [below]

theorem index_upper {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (s : ℝ) (L : V →ₗ[ℝ] E) (hn : ∀ v, v ≠ 0 → Negative P s (L v)) :
    Module.finrank ℝ V ≤ (D.below s).card := by
  let T : V →ₗ[ℝ] (↥(D.below s) → ℝ) :=
    LinearMap.pi (fun i => (P.B (D.b i.val)).comp L)
  have hk : T.ker = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    change v = 0
    by_contra hne
    apply (hn v hne).not_ge
    rw [D.sum_A,D.sum_B,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ D.below s
    · have he : P.B (D.b i) (L v) = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨i,hi⟩
      simp [he]
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (not_lt.mp (mt (D.mem_below).mpr hi)) (mul_self_nonneg _)
  have hu : Module.finrank ℝ T.range ≤ (D.below s).card := by simpa using T.range.finrank_le
  have he := T.finrank_range_add_finrank_ker
  rw [hk] at he
  rw [← he]; simpa using hu

def negativeSpace (s : ℝ) : (↥(D.below s) → ℝ) →ₗ[ℝ] E where
  toFun f := ∑ i : ↥(D.below s), f i • D.b i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem coord_neg (s : ℝ) (f : ↥(D.below s) → ℝ) (i : ↥(D.below s)) :
    P.B (D.b i) (D.negativeSpace s f) = f i := by
  change P.B (D.b i) (∑ j : ↥(D.below s), f j • D.b j) = f i
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,D.orth,mul_ite,mul_one,mul_zero,Subtype.val_inj]
  simp

theorem index_lower (s : ℝ) (f : ↥(D.below s) → ℝ) (hf : f ≠ 0) :
    Negative P s (D.negativeSpace s f) := by
  let x := D.negativeSpace s f
  have ha : P.A x x = ∑ i : ↥(D.below s), D.val i * (f i)^2 := by
    change P.A (∑ i : ↥(D.below s), f i • D.b i) x = _
    rw [map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,D.eval,show P.B (D.b i) x = f i from D.coord_neg s f i]; ring
  have hb : P.B x x = ∑ i : ↥(D.below s), (f i)^2 := by
    change P.B (∑ i : ↥(D.below s), f i • D.b i) x = _
    rw [map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,show P.B (D.b i) x = f i from D.coord_neg s f i,sq]
  change P.A x x < s*P.B x x
  rw [ha,hb,Finset.mul_sum]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (D.mem_below.mp i.property).le
    (sq_nonneg _)) ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (D.mem_below.mp i.property)
      (sq_pos_of_ne_zero hi)⟩
end Diag

end Flow

end Axial
end Drum
end
