-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialPhase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

abbrev Form (E : Type) [AddCommGroup E] [Module ℝ E] := LinearMap.BilinForm ℝ E
def Sym (A : Form E) := ∀ x y, A x y = A y x
def Pos (B : Form E) := ∀ x, x ≠ 0 → 0 < B x x

structure Pair (E : Type) [AddCommGroup E] [Module ℝ E] where
  A : Form E
  B : Form E
  sa : Sym A
  sb : Sym B
  pb : Pos B

theorem pos_nonneg {B : Form E} (hb : Pos B) (x : E) : 0 ≤ B x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (hb _ h).le

abbrev core (B : Form E) (hs : Sym B) (hp : Pos B) : InnerProductSpace.Core ℝ E where
  inner x y := B x y
  conj_inner_symm x y := hs _ _
  re_inner_nonneg x := pos_nonneg hp x
  add_left x y z := by change B (x+y) z = _; rw [map_add];rfl
  smul_left x y c := by change B (c • x) y = _; rw [map_smul];rfl
  definite x hx := by
    by_contra hne
    exact (hp x hne).ne' hx

abbrev Idx (E : Type) [AddCommGroup E] [Module ℝ E] := Fin (Module.finrank ℝ E)

structure Diag (P : Pair E) where
  b : Module.Basis (Idx E) ℝ E
  val : Idx E → ℝ
  orth : ∀ i j, P.B (b i) (b j) = if i = j then 1 else 0
  eval : ∀ i x, P.A (b i) x = val i * P.B (b i) x

noncomputable def diagonal [FiniteDimensional ℝ E] (P : Pair E) : Diag P := by
  letI h := core P.B P.sb P.pb
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore h.toCore
  let T : E →ₗ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp P.A)
  have ht (x y : E) : ⟪T x,y⟫ = P.A x y := InnerProductSpace.toDual_symm_apply
  have hsym : T.IsSymmetric := by
    intro x y
    rw [ht,real_inner_comm (T y) x,ht,P.sa]
  let b := hsym.eigenvectorBasis rfl
  refine ⟨b.toBasis,hsym.eigenvalues rfl,orthonormal_iff_ite.mp b.orthonormal,?_⟩
  intro i x
  change P.A (b i) x = _ * ⟪b i,x⟫
  rw [← ht,show T (b i) = hsym.eigenvalues rfl i • b i from
    hsym.apply_eigenvectorBasis rfl i,real_inner_smul_left]

namespace Diag
variable {P : Pair E} (D : Diag P)

theorem expn (x : E) : ∑ i, P.B (D.b i) x • D.b i = x := by
  have hc (i) : P.B (D.b i) x = D.b.repr x i := by
    conv_lhs => rw [← D.b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul,D.orth]
    simp [mul_ite]
  simp_rw [hc]
  exact D.b.sum_repr x

theorem sum_B (x y : E) :
    P.B x y = ∑ i, P.B (D.b i) x * P.B (D.b i) y := by
  conv_lhs => rw [← D.expn x]
  simp [map_sum,LinearMap.sum_apply]

theorem sum_A (x y : E) :
    P.A x y = ∑ i, D.val i * P.B (D.b i) x * P.B (D.b i) y := by
  conv_lhs => rw [← D.expn x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,D.eval]
  exact Finset.sum_congr rfl fun i _ => by ring

end Diag

end Flow

end Axial
end Drum
end
