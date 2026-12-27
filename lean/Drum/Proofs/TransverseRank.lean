-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseBase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

/-- The sum of the absolute diagonal entries in every orthonormal frame.
This is the finite trace estimate needed for the negative index. -/
def DiagBound (A : Mat m) (b : ℝ) : Prop :=
  ∀ O : Mat m, O.transpose * O = 1 → (∑ i, |(O.transpose * A * O) i i|) ≤ b

variable {A B : Mat m} {a b : ℝ}

theorem DiagBound.mono (h : DiagBound A a) (hab : a ≤ b) : DiagBound A b :=
  fun O hO => (h O hO).trans hab

theorem DiagBound.add (ha : DiagBound A a) (hb : DiagBound B b) : DiagBound (A + B) (a + b) := by
  intro O hO
  refine le_trans ?_ (add_le_add (ha O hO) (hb O hO))
  rw [mul_add, add_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem DiagBound.sub (ha : DiagBound A a) (hb : DiagBound B b) : DiagBound (A - B) (a + b) := by
  intro O hO
  refine le_trans ?_ (add_le_add (ha O hO) (hb O hO))
  rw [mul_sub, sub_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub _ _

theorem DiagBound.smul (ha : DiagBound A a) {t : ℝ} (ht : 0 ≤ t) : DiagBound (t • A) (t * a) := by
  intro O hO
  have h := mul_le_mul_of_nonneg_left (ha O hO) ht
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg ht, Finset.mul_sum] using h

theorem DiagBound.negative (ha : DiagBound A a) (ht : Matrix.trace A = 0) :
    negativeTrace A ≤ a / 2 := by
  unfold negativeTrace
  refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨O, hO, rfl⟩
  have htr : ∑ i, (O.transpose * A * O) i i = 0 := by
    change Matrix.trace (O.transpose * A * O) = 0
    rw [Matrix.trace_mul_comm, ← mul_assoc, mul_eq_one_comm.mp hO, one_mul, ht]
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ (ha O hO)
  conv_rhs => rw [← sub_zero (∑ i, |(O.transpose * A * O) i i|), ← htr]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_total 0 ((O.transpose * A * O) i i) with h | h
  · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]; linarith
  · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]; linarith

abbrev Vec (m : ℕ) := Fin m → ℝ

def len2 (u : Vec m) := ∑ i, u i ^ 2

theorem len2_nonneg (u : Vec m) : 0 ≤ len2 u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem len2_orthogonal (O : Mat m) (hO : O.transpose * O = 1) (u : Vec m) :
    len2 (O.transpose.mulVec u) = len2 u := by
  have hh : dotProduct (O.transpose.mulVec u) (O.transpose.mulVec u) = dotProduct u u := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, mul_eq_one_comm.mp hO, Matrix.one_mulVec]
  simpa only [dotProduct, len2, pow_two] using hh

theorem rank_one (u v : Vec m) : DiagBound (Matrix.vecMulVec u v) (√(len2 u) * √(len2 v)) := by
  intro O hO
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    ← len2_orthogonal O hO u, ← len2_orthogonal O hO v]
  simpa only [Matrix.vecMulVec_apply, abs_mul, sq_abs, len2] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |O.transpose.mulVec u j|)
      (fun j => |O.transpose.mulVec v j|)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def avg (μ : Measure X) (F : X → Mat m) : Mat m :=
  Matrix.of fun i j => ∫ x, F x i j ∂μ

def Entries (μ : Measure X) (F : X → Mat m) : Prop := ∀ i j, Integrable (fun x => F x i j) μ

variable {F : X → Mat m}

theorem avg_mul (h : Entries μ F) (O : Mat m) (i : Fin m) :
    (O.transpose * avg μ F * O) i i = ∫ x, (O.transpose * F x * O) i i ∂μ := by
  simp only [Matrix.mul_apply, avg, Matrix.of_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun k _ => (h k j).const_mul _
  · intro j _
    exact (integrable_finsetSum _ fun k _ => (h k j).const_mul _).mul_const _

theorem DiagBound.integral {w : X → ℝ} (hF : Entries μ F) (hw : Integrable w μ)
    (hf : ∀ᵐ x ∂μ, DiagBound (F x) (w x)) : DiagBound (avg μ F) (∫ x, w x ∂μ) := by
  intro O hO
  have hi (i : Fin m) : Integrable (fun x => |(O.transpose * F x * O) i i|) μ := by
    apply Integrable.abs
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun j _ =>
      (integrable_finsetSum _ fun k _ => (hF k j).const_mul _).mul_const _
  simp_rw [avg_mul hF]
  refine (Finset.sum_le_sum (fun i _ => abs_integral_le_integral_abs)).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hw
    (hf.mono fun x hx => hx O hO)

end Transverse
end Drum
end
