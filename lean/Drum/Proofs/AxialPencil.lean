-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialArg

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

open Complex (I)
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pencil (P : Pair E) (b : Module.Basis ι ℝ E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (P.A (b i) (b j) : ℂ) + (P.B (b i) (b j) : ℂ)*I

theorem congruence {P : Pair E} (D : Diag P) (b : Module.Basis (Idx E) ℝ E) :
    let R := (D.b.toMatrix b).map (Complex.ofRealHom)
    pencil P b = R.transpose * Matrix.diagonal (fun i => (D.val i:ℂ)+I) * R := by
  intro R
  have hc (i : Idx E) (x : E) : D.b.repr x i = P.B (D.b i) x := by
    conv_rhs => rw [← D.b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul,D.orth]
    simp [mul_ite]
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [pencil,Matrix.of_apply,Matrix.mul_diagonal,Matrix.transpose_apply,
    R,Matrix.map_apply,Module.Basis.toMatrix_apply,hc,Complex.ofRealHom_eq_coe]
  rw [D.sum_A,D.sum_B,Complex.ofReal_sum,Complex.ofReal_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

theorem det_angle_same {P : Pair E} (D : Diag P) (b : Module.Basis (Idx E) ℝ E) :
    HasAngle (pencil P b).det (phase D) := by
  let A := D.b.toMatrix b
  have ha : A * b.toMatrix D.b = 1 := by
    unfold A
    rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self]
  have hne : A.det ≠ 0 := by
    have h := congrArg Matrix.det ha
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  let R := A.map Complex.ofRealHom
  have hr : R.det = (A.det : ℂ) := (Complex.ofRealHom.map_det A).symm
  have hp := HasAngle.sum (fun i => angle_linear (D.val i))
  rw [congruence D,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  change HasAngle (R.det * _ * R.det) _
  rw [hr,mul_right_comm,← sq,← Complex.ofReal_pow]
  exact hp.pos (sq_pos_of_ne_zero hne)

theorem det_angle {P : Pair E} (D : Diag P) (b : Module.Basis ι ℝ E) :
    HasAngle (pencil P b).det (phase D) := by
  let e : ι ≃ Idx E := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Module.finrank_eq_card_basis b])
  have he : pencil P (b.reindex e) = Matrix.reindex e e (pencil P b) := by
    ext i j : 1
    simp [pencil]
  have h := det_angle_same D (b.reindex e)
  rwa [he,Matrix.det_reindex_self] at h

end Flow

end Axial
end Drum
end
