-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialStep
public import Drum.Proofs.AxialPencil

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
namespace Step

/-- Scalar Schur complement, written over a single new coordinate. -/
theorem schur {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℂ) (l : ι → ℂ) (t p d : ℂ) (hd : d ≠ 0) (ht : p^2 = -t*d) :
    (Matrix.fromBlocks
      (Matrix.of fun i j => Z i j - t*l i*l j)
      (Matrix.of fun i (_ : Unit) => p*l i)
      (Matrix.of fun (_ : Unit) j => p*l j)
      (Matrix.of fun (_ _ : Unit) => d)).det = d * Z.det := by
  let A : Matrix ι ι ℂ := Matrix.of fun i j => Z i j - t*l i*l j
  let B : Matrix ι Unit ℂ := Matrix.of fun i _ => p*l i
  let C : Matrix Unit ι ℂ := Matrix.of fun _ j => p*l j
  let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ => d
  letI hD : Invertible D := {
    invOf := Matrix.of fun _ _ => d⁻¹
    invOf_mul_self := by ext i j : 1; simp [Matrix.mul_apply,D,hd,Matrix.one_apply]
    mul_invOf_self := by ext i j : 1; simp [Matrix.mul_apply,D,hd,Matrix.one_apply]
  }
  have he : A - B * ⅟D * C = Z := by
    ext i j : 1
    change (A - B * (Matrix.of fun _ _ => d⁻¹ : Matrix Unit Unit ℂ) * C) i j = _
    simp [Matrix.mul_apply,A,B,C]
    field_simp
    linear_combination -l i*l j*ht
  change (Matrix.fromBlocks A B C D).det = _
  rw [Matrix.det_fromBlocks₂₂,he]
  simp [D,Matrix.det_unique]

def factor (c k : ℝ) : ℂ := 1/c - c*k^2/4 + k*I
def off (c k : ℝ) : ℂ := -(c*k)/2 + I

theorem factor_angle {c k : ℝ} (hc : 0 < c) :
    HasAngle (factor c k) (2 * Real.arctan (c*k/2)) := by
  have he : factor c k = ((c⁻¹:ℝ):ℂ) *
      ((1 + ((c*k/2:ℝ):ℂ)*I) * (1 + ((c*k/2:ℝ):ℂ)*I)) := by
    unfold factor
    push_cast
    have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
    linear_combination -4 * (c:ℂ)^2 * (k:ℂ)^2 * Complex.I_sq
  rw [he,two_mul]
  exact ((angle_step _).mul (angle_step _)).pos (inv_pos.mpr hc)

theorem factor_ne {c k : ℝ} (hk : 0 < k) : factor c k ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [factor,Complex.div_im,Complex.div_re,← Complex.ofReal_pow] at he
  exact hk.ne' he

theorem off_sq {c k : ℝ} (hc : 0 < c) :
    off c k ^ 2 = -(c:ℂ) * factor c k := by
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold off factor
  field_simp
  linear_combination 16 * Complex.I_sq

variable [FiniteDimensional ℝ E] {P : Pair E} {Q : Pair (E × ℝ)}
  {l : E →ₗ[ℝ] ℝ} {c k : ℝ}

theorem det_step (h : Step P Q l c k) (b : Module.Basis (Idx E) ℝ E) :
    (pencil Q (b.prod (Module.Basis.singleton Unit ℝ))).det =
      factor c k * (pencil P b).det := by
  let u := fun i => (l (b i) : ℂ)
  rw [← schur (pencil P b) u (c:ℂ) (off c k) (factor c k) (factor_ne h.kp) (off_sq h.cost)]
  congr 1
  ext i j : 1
  cases i <;> cases j <;>
    simp [pencil,h.nextA,h.nextB,Module.Basis.prod,off,factor,u] <;> ring

theorem increment (h : Step P Q l c k) (D : Diag P) (D' : Diag Q) :
    phase D' ≤ phase D + c*k := by
  obtain ⟨hl,hu⟩ := angle_gap D D' h
  have he := det_angle D' (D.b.prod (Module.Basis.singleton Unit ℝ))
  rw [det_step h, mul_comm] at he
  have hp := div_pos (mul_pos h.cost h.kp) (by norm_num : (0:ℝ) < 2)
  have hx := (det_angle D D.b).mul (factor_angle (k := k) h.cost)
  have heq := he.increment hx hl hu (by linarith [Real.arctan_pos.mpr hp])
    (by linarith [Real.arctan_lt_pi_div_two (c*k/2)])
  linarith [Real.arctan_le_self hp.le]

end Step

end Flow

end Axial
end Drum
end
