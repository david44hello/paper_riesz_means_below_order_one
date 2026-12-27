-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.TransverseMatrix

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Speed
open Matrix Complex
open scoped Matrix.Norms.Operator
open Phase
variable {m : ℕ}


lemma lift_mul (A B : Mat m) : liftMat (A * B) = liftMat A * liftMat B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma lift_one : liftMat (1 : Mat m) = 1 := by
  ext i j
  simp [liftMat, Matrix.one_apply, apply_ite Complex.ofReal]

lemma lift_transpose (A : Mat m) : liftMat A.transpose = (liftMat A)ᴴ := by
  ext i j
  simp [liftMat]

lemma lift_trace (A : Mat m) : (liftMat A).trace = (A.trace : ℂ) := by
  simp [Matrix.trace, liftMat]

lemma hermitian_corr {R L : Mat m} (hr : R.PosDef) (hl : L.IsHermitian) :
    (R⁻¹ * (L - (R * R) * (R * R)) * R⁻¹).IsHermitian := by
  change _ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_sub, hr.isHermitian.eq,
    hr.isHermitian.inv.eq, hl.eq, Matrix.mul_assoc]

lemma real_diagonal {C : Mat m} (h : C.IsHermitian) :
    ∃ O : Mat m, O.transpose * O = 1 ∧
      ∃ v : Fin m → ℝ, O.transpose * C * O = diagonal v := by
  refine ⟨h.eigenvectorUnitary, ?_, RCLike.ofReal ∘ h.eigenvalues, ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · rw [← conjTranspose_eq_transpose_of_trivial, ← h.conjStarAlgAut_star_eigenvectorUnitary,
        Unitary.conjStarAlgAut_star_apply]
    rfl

lemma rotate {α : Type} [CommRing α] (A B P Q : Matrix (Fin m) (Fin m) α) (h : P * Q = 1) :
    Matrix.trace ((Q * A * P) * (Q * B * P)) = Matrix.trace (A * B) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Q * A), h, mul_one,
    Matrix.trace_mul_comm _ P]
  simp only [← Matrix.mul_assoc, h, one_mul]

lemma row_norm {Z : CMat m} (h : Z * Zᴴ = 1) (i : Fin m) :
    ∑ j, ‖Z i j‖ ^ 2 = 1 := by
  have e := congrArg (fun M : CMat m => (M i i).re) h
  simpa [Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply] using e

def velocity (F C : Mat m) (W : CMat m) : ℝ :=
  F.trace + (C.trace - (Matrix.trace (liftMat C * W)).re) / 2

theorem velocity_diag (F C : Mat m) (W : CMat m)
    (hC : C.IsHermitian) (hw : Wᴴ * W = 1) :
    ∃ O : Mat m, O.transpose * O = 1 ∧
        let Z := (liftMat O)ᴴ * W * liftMat O
        (∀ i, ∑ j, ‖Z i j‖ ^ 2 = 1) ∧
        velocity F C W = Matrix.trace F +
          ∑ i, (1 - (Z i i).re) / 2 * (O.transpose * C * O) i i := by
  obtain ⟨O, ho, v, hc⟩ := real_diagonal hC
  let P := liftMat O
  let Z := Pᴴ * W * P
  have hp : Pᴴ * P = 1 := by
    rw [show P = liftMat O from rfl, ← lift_transpose, ← lift_mul, ho, lift_one]
  have hp' := mul_eq_one_comm.mp hp
  have hw' := mul_eq_one_comm.mp hw
  refine ⟨O, ho, ?_, ?_⟩
  · refine row_norm (Z := Z) ?_
    simp only [Z, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Pᴴ * W), hp', mul_one, ← Matrix.mul_assoc,
      Matrix.mul_assoc Pᴴ, hw', mul_one, hp]
  · have hh : Pᴴ * liftMat C * P = diagonal (fun i => (v i : ℂ)) := by
      rw [show P = liftMat O from rfl, ← lift_transpose, ← lift_mul, ← lift_mul, hc]
      ext i j
      simp [liftMat, diagonal_apply, apply_ite Complex.ofReal]
    have he := rotate (liftMat C) W P Pᴴ hp'
    rw [hh] at he
    have htr : C.trace = ∑ i, v i := by
      rw [← Matrix.trace_diagonal, ← hc, Matrix.trace_mul_comm _ O,
        ← Matrix.mul_assoc, mul_eq_one_comm.mp ho, one_mul]
    unfold velocity
    rw [← he, htr, hc]
    change _ + ((∑ i, v i) - (Matrix.trace (diagonal (fun i => (v i : ℂ)) * Z)).re) / 2 =
      _ + ∑ i, (1 - (Z i i).re) / 2 * (diagonal v) i i
    simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      diagonal_apply_eq, ← Finset.sum_sub_distrib, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

end Speed

end Drum
end
