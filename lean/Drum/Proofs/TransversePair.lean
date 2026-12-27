-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseTrial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n N : ℕ}

def height (p : Euc n) := √(1 - ‖p‖ ^ 2)

def m0weight (p : Euc n) := 1 / (height p * √(height p))
def m1weight (p : Euc n) := 1 / √(height p)

theorem height_pos {p : Euc n} (hp : ‖p‖ < 1) : 0 < height p :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg p])

theorem height_sq {p : Euc n} (hp : ‖p‖ < 1) : height p ^ 2 = 1 - ‖p‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg p])

def coordPhase (p y : Euc n) := ⟪p, y⟫

def realMode (p : Euc n) (s : ℝ) (y : Euc n) := √s * cos (coordPhase p y)
def imagMode (p : Euc n) (s : ℝ) (y : Euc n) := √s * sin (coordPhase p y)

theorem phase_smooth (p : Euc n) : Smooth (coordPhase p) := by
  exact (innerSL ℝ p).contDiff

theorem phase_pd (p : Euc n) (i : Fin n) (y : Euc n) : pd i (coordPhase p) y = p i := by
  have h := pd_line ((phase_smooth p).differentiable (by simp)) i y
  simp only [coordPhase, inner_add_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
  exact h.unique (by simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (p i)).const_add ⟪p, y⟫))

theorem real_smooth (p : Euc n) (s : ℝ) : Smooth (realMode p s) :=
  contDiff_const.mul (phase_smooth p).cos
theorem imag_smooth (p : Euc n) (s : ℝ) : Smooth (imagMode p s) :=
  contDiff_const.mul (phase_smooth p).sin

theorem real_pd (p : Euc n) (s : ℝ) (i : Fin n) :
    pd i (realMode p s) = fun y => -p i * imagMode p s y := by
  ext y
  have he := ((phase_smooth p).differentiable (by simp) y).hasFDerivAt.cos.const_mul (√s)
  have hp := phase_pd p i y
  unfold pd at hp
  unfold pd realMode imagMode
  rw [he.fderiv]
  simp [hp, smul_eq_mul]
  ring

theorem imag_pd (p : Euc n) (s : ℝ) (i : Fin n) :
    pd i (imagMode p s) = fun y => p i * realMode p s y := by
  ext y
  have he := ((phase_smooth p).differentiable (by simp) y).hasFDerivAt.sin.const_mul (√s)
  have hp := phase_pd p i y
  unfold pd at hp
  unfold pd realMode imagMode
  rw [he.fderiv]
  simp [hp, smul_eq_mul]
  ring

theorem pd_const_mul {w : Euc n → ℝ} (hw : Smooth w) (a : ℝ) (i : Fin n) (x : Euc n) :
    pd i (fun z => a * w z) x = a * pd i w x := by
  unfold pd
  rw [((hw.differentiable (by simp) x).hasFDerivAt.const_mul a).fderiv]
  rfl

theorem real_lap {p : Euc n} (hp : ‖p‖ < 1) (s : ℝ) (y : Euc n) :
    lap (realMode p s) y = (height p ^ 2 - 1) * realMode p s y := by
  rw [height_sq hp, EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using (show lap (realMode p s) y =
      (1 - (∑ i, p i ^ 2) - 1) * realMode p s y by
    unfold lap
    rw [sub_right_comm, sub_self, zero_sub, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_pd, pd_const_mul (imag_smooth p s), imag_pd]; ring)

theorem imag_lap {p : Euc n} (hp : ‖p‖ < 1) (s : ℝ) (y : Euc n) :
    lap (imagMode p s) y = (height p ^ 2 - 1) * imagMode p s y := by
  rw [height_sq hp, EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using (show lap (imagMode p s) y =
      (1 - (∑ i, p i ^ 2) - 1) * imagMode p s y by
    unfold lap
    rw [sub_right_comm, sub_self, zero_sub, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [imag_pd, pd_const_mul (real_smooth p s), real_pd]; ring)

theorem pair_sq (p : Euc n) {s : ℝ} (hs : 0 ≤ s) (y : Euc n) :
    realMode p s y ^ 2 + imagMode p s y ^ 2 = s := by
  unfold realMode imagMode
  rw [mul_pow, mul_pow, Real.sq_sqrt hs, ← mul_add, add_comm, Real.sin_sq_add_cos_sq, mul_one]

def spectrum (g : Euc n → ℝ) (p : Euc n) :=
  (∫ y, g y * cos (coordPhase p y)) ^ 2 + (∫ y, g y * sin (coordPhase p y)) ^ 2

/-- A finite positive quadrature of the open unit ball in angular variables. -/
structure Sample (n N : ℕ) where
  p : Fin N → Euc n
  weight : Vec N
  mem : ∀ j, ‖p j‖ < 1
  nonneg : ∀ j, 0 ≤ weight j

namespace Sample

variable (S : Sample n N)

def sum (A : Euc n → ℝ) := ∑ j, S.weight j * A (S.p j)

def upper (A : Euc n → ℝ) (b : ℝ) : Prop :=
  S.sum A ≤ b ∧ ∀ g : Euc n,
    S.sum (fun p => A p * coordPhase p g ^ 2) ≤ (‖g‖ / √n) ^ 2 * b

def f : Vec (N+N) :=
  Fin.append (fun j => height (S.p j)) (fun j => height (S.p j))

def row (y : Euc n) : Vec (N+N) :=
  Fin.append (fun j => realMode (S.p j) (S.weight j) y) (fun j => imagMode (S.p j) (S.weight j) y)

def slope (y g : Euc n) : Vec (N+N) :=
  Fin.append (fun j => -coordPhase (S.p j) g * imagMode (S.p j) (S.weight j) y)
    (fun j => coordPhase (S.p j) g * realMode (S.p j) (S.weight j) y)

theorem row_sum (A : ℝ → ℝ) (y : Euc n) :
    (∑ j, S.row y j ^ 2 * A (S.f j)) = S.sum (fun p => A (height p)) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row, f, Fin.append_left, Fin.append_right, ← add_mul, pair_sq _ (S.nonneg j)]

theorem slope_sum (A : ℝ → ℝ) (y g : Euc n) :
    (∑ j, S.slope y g j ^ 2 * A (S.f j)) =
      S.sum (fun p => A (height p) * coordPhase p g ^ 2) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [slope, f, Fin.append_left, Fin.append_right, mul_pow, neg_sq]
  linear_combination coordPhase (S.p j) g ^ 2 * A (height (S.p j)) *
    pair_sq (S.p j) (S.nonneg j) y

theorem pos (j : Fin (N+N)) : 0 < S.f j := by
  refine Fin.addCases (m := N) (n := N) (fun l => ?_) (fun l => ?_) j
  · simpa only [f, Fin.append_left] using height_pos (S.mem l)
  · simpa only [f, Fin.append_right] using height_pos (S.mem l)

theorem phase_dot (p g : Euc n) : coordPhase p g = ∑ j, g j * p j := by
  simp [coordPhase, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem slope_eq (y g : Euc n) (j : Fin (N+N)) :
    S.slope y g j = ∑ k, g k * pd k (fun z => S.row z j) y := by
  refine Fin.addCases (m := N) (n := N) (fun l => ?_) (fun l => ?_) j
  · simp only [slope, row, Fin.append_left, real_pd, phase_dot, neg_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [slope, row, Fin.append_right, imag_pd, phase_dot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

structure Accurate (δ : ℝ) : Prop where
  plus : weylConst (1/2) n - δ ≤ S.sum height
  minus : S.sum (fun p => 1 / height p) ≤ weylConst (-1/2) n
  h0 : S.upper m0weight (weylConst (-3/4) n)
  h1 : S.upper m1weight (weylConst (-1/4) n)

variable {S} {δ : ℝ}

def Accurate.frame (h : S.Accurate δ) : Frame n (N+N) where
  f := S.f
  pos := S.pos
  row := S.row
  slope := S.slope
  plus := S.sum height
  minus := S.sum (fun p => 1 / height p)
  sum_f := by
    intro y
    simpa only [sumPlus, id, mul_comm] using S.row_sum id y
  sum_inv := by
    intro y
    simpa only [sumMinus, div_eq_mul_inv, one_mul] using S.row_sum (fun x => 1 / x) y
  rows := by
    intro y g
    constructor
    · simpa only [m0, div_eq_mul_inv, one_mul, m0weight] using
        (S.row_sum (fun x => 1 / (x * √x)) y).trans_le h.h0.1
    · simpa only [m1, div_eq_mul_inv, one_mul, m1weight] using
        (S.row_sum (fun x => 1 / √x) y).trans_le h.h1.1
    · simpa only [m0, div_eq_mul_inv, one_mul, m0weight] using
        (S.slope_sum (fun x => 1 / (x * √x)) y g).trans_le (h.h0.2 g)
    · simpa only [m1, div_eq_mul_inv, one_mul, m1weight] using
        (S.slope_sum (fun x => 1 / √x) y g).trans_le (h.h1.2 g)

theorem Accurate.modes (h : S.Accurate δ) : Modes h.frame := by
  refine ⟨?_, ?_, S.slope_eq⟩
  · intro j
    refine Fin.addCases (m := N) (n := N) (fun l => ?_) (fun l => ?_) j
    · simpa only [frame, row, Fin.append_left] using real_smooth (S.p l) (S.weight l)
    · simpa only [frame, row, Fin.append_right] using imag_smooth (S.p l) (S.weight l)
  · intro j y
    refine Fin.addCases (m := N) (n := N) (fun l => ?_) (fun l => ?_) j
    · simpa only [frame, row, f, Fin.append_left] using real_lap (S.mem l) (S.weight l) y
    · simpa only [frame, row, f, Fin.append_right] using imag_lap (S.mem l) (S.weight l) y

end Sample

end Transverse
end Drum
end
