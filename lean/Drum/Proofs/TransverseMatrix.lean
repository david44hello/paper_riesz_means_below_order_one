-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseRank

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem orthogonal_entry (O : Mat m) (hO : O.transpose * O = 1) (i j : Fin m) : |O i j| ≤ 1 := by
  have he : ∑ k, O k j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using congrArg (fun N : Mat m => N j j) hO
  have hu := (Finset.single_le_sum (f := fun k => O k j ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ i)).trans_eq he
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

def total (A : Mat m) := ∑ i, ∑ j, |A j i|

theorem diagonal_total (A O : Mat m) (hO : O.transpose * O = 1) (i : Fin m) :
    |(O.transpose * A * O) i i| ≤ total A := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (orthogonal_entry O hO j i)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (orthogonal_entry O hO k i))

theorem test_le (A O : Mat m) (hO : O.transpose * O = 1) :
    (∑ i, max (-(O.transpose * A * O) i i) 0) ≤ negativeTrace A := by
  refine le_csSup ?_ ⟨O, hO, rfl⟩
  refine ⟨∑ _i : Fin m, total A, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact Finset.sum_le_sum fun i _ => max_le
    ((neg_le_abs _).trans (diagonal_total A R hR i)) ((abs_nonneg _).trans (diagonal_total A R hR i))

theorem trace_diff (A B : Mat m) : negativeTrace A - negativeTrace B ≤ m * total (A - B) := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨R, hR, rfl⟩
  refine le_trans ?_ (add_le_add le_rfl (test_le B R hR))
  rw [show (m : ℝ) * total (A - B) = ∑ _i : Fin m, total (A - B) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := diagonal_total (A-B) R hR i
  rw [mul_sub, sub_mul, Matrix.sub_apply] at he
  have h := abs_le.mp he
  refine max_le ?_ ?_
  · linarith only [h.1, le_max_left (-(R.transpose * B * R) i i) 0]
  · exact add_nonneg ((abs_nonneg _).trans he) (le_max_right _ _)

theorem trace_cont : Continuous (negativeTrace (m := m)) := by
  refine continuous_iff_continuousAt.mpr fun A => ?_
  have hc : Continuous (fun B : Mat m => (m : ℝ) * total (B - A)) := by
    unfold total
    apply continuous_const.mul
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => by
      simp only [Matrix.sub_apply]; fun_prop
  have ht : Tendsto (fun B : Mat m => (m : ℝ) * total (B - A)) (𝓝 A) (𝓝 0) := by
    simpa [total] using hc.tendsto A
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun B => ?_) ht
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨trace_diff B A, by simpa only [total, Matrix.sub_apply, abs_sub_comm] using trace_diff A B⟩

def form (A : Mat m) (x : Vec m) := ∑ j, ∑ k, x k * A k j * x j

theorem form_conj (A O : Mat m) (i : Fin m) :
    (O.transpose * A * O) i i = form A (fun j => O j i) := by
  simp only [form, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

theorem form_diag (A : Mat m) (r x : Vec m) :
    form (Matrix.diagonal r * A * Matrix.diagonal r) x =
      form A (fun i => r i * x i) := by
  unfold form
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem form_sum (A B C : Mat m) (x : Vec m) :
    form (A - B + C) x = form A x - form B x + form C x := by
  simp only [form, Matrix.add_apply, Matrix.sub_apply, add_mul, mul_add, sub_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem form_one (x : Vec m) : form 1 x = len2 x := by
  simp [form, Matrix.one_apply, len2, pow_two]

theorem diag_inv (r : Vec m) (hr : ∀ i, 0 < r i) :
    (Matrix.diagonal r)⁻¹ = Matrix.diagonal (fun i => (r i)⁻¹) := by
  have hh : Matrix.diagonal r * Matrix.diagonal (fun i => (r i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have he : (fun i => r i * (r i)⁻¹) = (fun _ => (1 : ℝ)) := by
      ext i; exact mul_inv_cancel₀ (hr i).ne'
    rw [he, Matrix.diagonal_one]
  exact Matrix.inv_eq_right_inv hh

theorem diag_test (A : CountSlice d m) (r : Vec m) (hr : ∀ i, 0 < r i)
    (hR : A.R = Matrix.diagonal r) (t : ℝ)
    (hT : ∀ x, form (A.T t) x ≤ len2 x) (hQ : ∀ x, 0 ≤ form (A.Q t) x)
    (O : Mat m) (i : Fin m) : 0 ≤ (O.transpose * A.D t * O) i i := by
  rw [form_conj, CountSlice.D, form_sum, hR, diag_inv r hr, form_diag (A.T t),
    form_diag (A.Q t)]
  have he (x : Vec m) :
      form (Matrix.diagonal r * Matrix.diagonal r) x = len2 (fun j => r j * x j) := by
    simpa only [mul_one, form_one] using form_diag 1 r x
  rw [he]
  exact add_nonneg (sub_nonneg.mpr (hT _)) (hQ _)

theorem SL_cont (A : CountSlice d m) (hT : Continuous A.T) (hQ : Continuous A.Q)
    (hK : Continuous A.K) (hE : Continuous A.E) :
    Continuous A.L ∧ Continuous A.signal ∧ Continuous (fun t => negativeTrace (A.H t)) ∧
      Continuous (phaseBound A.R A.L) := by
  have hl : Continuous A.L := by unfold CountSlice.L; fun_prop
  refine ⟨hl, ?_, ?_, ?_⟩
  · unfold CountSlice.signal; fun_prop
  · apply trace_cont.comp
    unfold CountSlice.H; fun_prop
  · unfold phaseBound
    apply continuous_const.sub
    apply trace_cont.comp
    fun_prop

end Transverse
end Drum
end
