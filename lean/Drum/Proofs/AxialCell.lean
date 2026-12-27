-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialLimitPhase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

section Local
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def riesz (D : Form X) : X →ₗ[ℝ] X :=
  (InnerProductSpace.toDual ℝ X).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp D)

theorem riesz_eq (D : Form X) (u v : X) : ⟪riesz D u,v⟫ = D u v :=
  InnerProductSpace.toDual_symm_apply

def gram (T : X →ₗ[ℝ] Y) : Form X :=
  LinearMap.compl₂ ((innerₗ Y).comp T) T

theorem gram_eq (T : X →ₗ[ℝ] Y) (u v : X) : gram T u v = ⟪T u,T v⟫ := rfl

def cellPair {D : Form X} (hs : Sym D) (hp : Pos D) (Z₀ Z₁ : X →ₗ[ℝ] Y) : Pair X where
  B := D
  pb := hp
  sb := hs
  A := gram (riesz D) + gram Z₀ + (3:ℝ) • gram Z₁
  sa := by
    intro x y
    change ⟪riesz D x,riesz D y⟫ + ⟪Z₀ x,Z₀ y⟫ + 3*⟪Z₁ x,Z₁ y⟫ =
      ⟪riesz D y,riesz D x⟫ + ⟪Z₀ y,Z₀ x⟫ + 3*⟪Z₁ y,Z₁ x⟫
    rw [real_inner_comm (riesz D y),real_inner_comm (Z₀ y),real_inner_comm (Z₁ y)]

variable {D : Form X} (hs : Sym D) (hp : Pos D) (Z₀ Z₁ : X →ₗ[ℝ] Y)
theorem cell_eq (u : X) :
    (cellPair hs hp Z₀ Z₁).A u u =
      ‖riesz D u‖^2 + ‖Z₀ u‖^2 + 3 * ‖Z₁ u‖^2 := by
  simp only [cellPair,LinearMap.add_apply,LinearMap.smul_apply,gram_eq,real_inner_self_eq_norm_sq]
  rfl

theorem mode_pos (T : Diag (cellPair hs hp Z₀ Z₁)) (i : Idx X) : 0 < T.val i := by
  have he := T.eval i (T.b i)
  rw [cell_eq,T.orth,ite_eq_left rfl,mul_one] at he
  have ht : riesz D (T.b i) ≠ 0 := by
    intro hz
    have h : D (T.b i) (T.b i) = 1 := (T.orth i i).trans (ite_eq_left rfl)
    rw [← riesz_eq,hz,inner_zero_left] at h
    exact zero_ne_one h
  rw [← he]
  have := norm_pos_iff.mpr ht
  positivity

theorem trace_sum (T : Diag (cellPair hs hp Z₀ Z₁)) (b : OrthonormalBasis (Idx X) ℝ X) :
    ∑ i, ‖riesz D (T.b i)‖^2 = ∑ j, D (b j) (b j) := by
  have he (i : Idx X) : ‖riesz D (T.b i)‖^2 = ∑ j, D (T.b i) (b j) * D (T.b i) (b j) := by
    rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (riesz D (T.b i)) (b j),riesz_eq]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (T.sum_B (b j) (b j)).symm

theorem dual_square (D : Form X) (u y : X) :
    2 * D u y - ‖y‖^2 ≤ ‖riesz D u‖^2 := by
  have h := sq_nonneg ‖riesz D u - y‖
  rw [norm_sub_sq_real,riesz_eq] at h
  linarith

theorem kinetic_sum (T : Diag (cellPair hs hp Z₀ Z₁)) (y : X) :
    (∑ i, D (T.b i) y ^ 2 / T.val i) ≤ ‖y‖^2 := by
  let w := ∑ i, (D (T.b i) y / T.val i) • T.b i
  have he (i) : (cellPair hs hp Z₀ Z₁).B (T.b i) w = D (T.b i) y / T.val i := by
    unfold w
    simp only [map_sum,map_smul,smul_eq_mul,T.orth]
    simp [mul_ite]
  have ha : (cellPair hs hp Z₀ Z₁).A w w = ∑ i, D (T.b i) y ^ 2 / T.val i := by
    rw [T.sum_A]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he]
    change T.val i * (D (T.b i) y / T.val i) * (D (T.b i) y / T.val i) = _
    have hi := mode_pos hs hp Z₀ Z₁ T i
    field_simp
  have hb : D w y = ∑ i, D (T.b i) y ^ 2 / T.val i := by
    refine (T.sum_B w y).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [he];change _ * D (T.b i) y = _
    ring
  rw [cell_eq] at ha
  linarith [dual_square D w y,sq_nonneg ‖Z₀ w‖,sq_nonneg ‖Z₁ w‖]

theorem price_sum (T : Diag (cellPair hs hp Z₀ Z₁)) {a b : ℝ}
    (ha : ∀ m (f : Fin m → X), Orthonormal ℝ f → ∑ i, D (f i) (f i) ≤ a)
    (hb : ∀ m (f : Fin m → X), Normal D f →
      ∑ i, (‖Z₀ (f i)‖^2 + 3*‖Z₁ (f i)‖^2) ≤ b) :
    ∑ i, T.val i ≤ a + b := by
  let e := stdOrthonormalBasis ℝ X
  have he (i) : T.val i = ‖riesz D (T.b i)‖^2 + (‖Z₀ (T.b i)‖^2 + 3*‖Z₁ (T.b i)‖^2) := by
    have h := T.eval i (T.b i)
    rw [T.orth,ite_eq_left rfl,mul_one,cell_eq,add_assoc] at h
    exact h.symm
  simp_rw [he]
  rw [Finset.sum_add_distrib,trace_sum hs hp Z₀ Z₁ T e]
  exact add_le_add (ha _ e e.orthonormal) (hb _ T.b T.orth)

theorem payment_sum (T : Diag (cellPair hs hp Z₀ Z₁)) (x y w : X) {h : ℝ} (hh : 0 < h) :
    (∑ i, (D (T.b i) (y-x)^2/(h * T.val i) - h*T.val i *
      (D (T.b i) x + D (T.b i) (y-x)/2)^2)) ≤ action h D Z₀ Z₁ x y w := by
  rw [Finset.sum_sub_distrib]
  refine sub_le_sub ?_ ?_
  · have ht := div_le_div_of_nonneg_right (kinetic_sum hs hp Z₀ Z₁ T (y-x)) hh.le
    rw [Finset.sum_div] at ht
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ht
    ring
  · have hpot : 2*D (mid x y) w - ‖w‖^2 +
        ‖Z₀ (mid x y)‖^2 + 3*‖Z₁ (mid x y)‖^2 ≤
        (cellPair hs hp Z₀ Z₁).A (mid x y) (mid x y) := by
      rw [cell_eq]
      linarith [dual_square D (mid x y) w]
    refine (mul_le_mul_of_nonneg_left hpot hh.le).trans_eq ?_
    rw [T.sum_A,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change h * (T.val i * D (T.b i) (mid x y) * D (T.b i) (mid x y)) = _
    rw [mid,map_smul,smul_eq_mul,map_add,map_sub]
    ring
end Local

end Flow

end Axial
end Drum
end
