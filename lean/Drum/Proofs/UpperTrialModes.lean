-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialMinmax

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-- Successive modes from weak compactness, with a one-sided form bound. -/
structure Modes (U : Set (Euc d)) (b : ℕ → H d) : Prop where
  mem : ∀ j, b j ∈ form U
  unit : ∀ j, ‖low (b j)‖ ^ 2 = 1
  bound : ∀ j, ‖b j‖ ^ 2 ≤ 1 + dirichletEig0 U j
  orth : ∀ i j, i ≠ j → ⟪low (b i), low (b j)⟫ = 0

theorem makeModes (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) :
    ∃ b : ℕ → H d, Modes U b := by
  choose pick hp hu hb ho using fun n (b : ℕ → H d) => nextMode hd hU b n
  let t : ℕ → ℕ → H d := Nat.rec 0 fun n b => Function.update b n (pick n b)
  let f (n : ℕ) := pick n (t n)
  have stable (i n : ℕ) (hi : i < n) : t n i = f i := by
    induction n with
    | zero => omega
    | succ n ih =>
      change Function.update (t n) n (f n) i = _
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h | h
      · subst n
        rw [Function.update_self]
      · rw [Function.update_of_ne h.ne, ih h]
  have ortho (i j : ℕ) (h : i < j) : ⟪low (f i), low (f j)⟫ = 0 := by
    rw [← stable i j h]
    exact ho j (t j) i h
  refine ⟨f, fun j => hp j (t j), fun j => hu j (t j), fun j => hb j (t j), ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ortho i j h
  · rw [real_inner_comm]
    exact ortho j i h

theorem diagNorm {n : ℕ} (v : Fin n → H d) (x : Fin n → ℝ)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i, x i • v i‖ ^ 2 = ∑ i, x i ^ 2 * ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, ho i j hji.symm, mul_zero, mul_zero]

theorem diagBound {j : ℕ} (v : Fin (j+1) → H d) (hv : ∀ i, v i ∈ form U)
    (ho : ∀ i k, i ≠ k → ⟪v i, v k⟫ = 0)
    (hl : ∀ i k, i ≠ k → ⟪low (v i), low (v k)⟫ = 0) :
    ∃ i, (1 + dirichletEig0 U j) * ‖low (v i)‖ ^ 2 ≤ ‖v i‖ ^ 2 := by
  obtain ⟨x,hx,he⟩ := formDirection v hv
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx0
  have eq : low (∑ i, x i • v i) = ∑ i, x i • low (v i) := by
    change lowL d _ = ∑ i, x i • lowL d (v i)
    rw [map_sum]
    simp only [map_smul]
  rw [eq, diagNorm _ _ hl, diagNorm _ _ ho, Finset.mul_sum] at he
  by_contra! h
  apply he.not_gt
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i).le (sq_nonneg _)
  · rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (h k) (sq_pos_of_ne_zero hk)

variable {b : ℕ → H d}

/-- The lower bound on the orthogonal complement of the first j modes. -/
def Lower (U : Set (Euc d)) (b : ℕ → H d) (j : ℕ) : Prop :=
  ∀ z ∈ form U, (∀ i < j, ⟪low (b i), low z⟫ = 0) →
    (1 + dirichletEig0 U j) * ‖low z‖ ^ 2 ≤ ‖z‖ ^ 2

/-- The weak eigenvalue equation in weighted Fourier coordinates. -/
def Eigen (U : Set (Euc d)) (b : ℕ → H d) (j : ℕ) : Prop :=
  ∀ z ∈ form U, ⟪b j, z⟫ = (1 + dirichletEig0 U j) * ⟪low (b j), low z⟫

theorem lowerStep (hb : Modes U b) {j : ℕ}
    (ih : ∀ i < j, Lower U b i ∧ Eigen U b i) : Lower U b j := by
  intro z hz hz'
  let v : Fin (j+1) → H d := Fin.cons z fun i : Fin j => b i.val
  have hv (i) : v i ∈ form U := by
    cases i using Fin.cases
    · exact hz
    · exact hb.mem _
  have hl (i k) (h : i ≠ k) : ⟪low (v i), low (v k)⟫ = 0 := by
    cases i using Fin.cases <;> cases k using Fin.cases
    · exact (h rfl).elim
    · rename_i k
      rw [real_inner_comm]
      exact hz' _ k.isLt
    · rename_i i
      exact hz' _ i.isLt
    · rename_i i k
      exact hb.orth i.val k.val (fun he => h (congrArg Fin.succ (Fin.ext he)))
  have ho (i k) (h : i ≠ k) : ⟪v i, v k⟫ = 0 := by
    cases i using Fin.cases
    · cases k using Fin.cases
      · exact (h rfl).elim
      · rename_i k
        rw [real_inner_comm]
        exact ((ih k.val k.isLt).2 z hz).trans (by rw [hz' _ k.isLt, mul_zero])
    · rename_i i
      exact ((ih i.val i.isLt).2 _ (hv k)).trans (by
        rw [show ⟪low (b i.val), low (v k)⟫ = 0 from hl _ _ h, mul_zero])
  obtain ⟨i, hi⟩ := diagBound v hv ho hl
  cases i using Fin.cases
  · exact hi
  · rename_i i
    change (1 + dirichletEig0 U j) * ‖low (b i.val)‖ ^ 2 ≤ ‖b i.val‖ ^ 2 at hi
    rw [hb.unit, mul_one] at hi
    exact (mul_le_mul_of_nonneg_right (hi.trans (hb.bound _)) (sq_nonneg _)).trans
      ((ih i.val i.isLt).1 z hz (fun k hk => hz' k (hk.trans i.isLt)))

theorem low_add_scale (u v : H d) (t : ℝ) :
    low (u + t • v) = low u + t • low v := by
  change lowL d _ = lowL d u + t • lowL d v
  rw [map_add, map_smul]

theorem vary {u v : H d} {r : ℝ} (hu : ‖u‖ ^ 2 ≤ r * ‖low u‖ ^ 2)
    (h : ∀ t : ℝ, r * ‖low (u + t • v)‖ ^ 2 ≤ ‖u + t • v‖ ^ 2) :
    ⟪u, v⟫ = r * ⟪low u, low v⟫ := by
  let A := ‖v‖ ^ 2 - r * ‖low v‖ ^ 2
  let B := 2 * (⟪u, v⟫ - r * ⟪low u, low v⟫)
  have hq (t : ℝ) : 0 ≤ A * (t * t) + B * t + 0 := by
    have he := h t
    rw [low_add_scale, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
      real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs] at he
    unfold A B
    linarith only [hu, he]
  have hd := discrim_le_zero hq
  simp only [discrim, mul_zero, sub_zero] at hd
  have hz : B = 0 := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  unfold B at hz
  linarith

theorem eigenStep (hb : Modes U b) {j : ℕ}
    (ih : ∀ i < j, Lower U b i ∧ Eigen U b i) (hl : Lower U b j) : Eigen U b j := by
  let Q (n : ℕ) := ∀ z ∈ form U, (∀ i < n, ⟪low (b i), low z⟫ = 0) →
    ⟪b j, z⟫ = (1 + dirichletEig0 U j) * ⟪low (b j), low z⟫
  have hq : Q j := by
    intro z hz ho
    apply vary
    · rw [hb.unit, mul_one]
      exact hb.bound j
    · intro t
      apply hl _ ((form U).add_mem (hb.mem j) ((form U).smul_mem t hz))
      intro i hi
      rw [low_add_scale, inner_add_right, real_inner_smul_right, hb.orth _ _ hi.ne,
        ho i hi, mul_zero, add_zero]
  have step (n : ℕ) (hn : n < j) (h : Q (n+1)) : Q n := by
    intro z hz ho
    let t := -⟪low (b n), low z⟫
    have he := h (z + t • b n) ((form U).add_mem hz ((form U).smul_mem _ (hb.mem n)))
      (fun i hi => by
        rw [low_add_scale, inner_add_right, real_inner_smul_right]
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hi | hi
        · subst i
          rw [real_inner_self_eq_norm_sq, hb.unit, mul_one, add_neg_cancel]
        · rw [ho _ hi, hb.orth _ _ hi.ne, mul_zero, add_zero])
    have hzero : ⟪b j, b n⟫ = 0 := by
      rw [real_inner_comm, (ih n hn).2 _ (hb.mem j), hb.orth n j hn.ne, mul_zero]
    rwa [low_add_scale, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hzero, hb.orth j n hn.ne', mul_zero, add_zero, add_zero] at he
  have hall (n : ℕ) : Q (j-n) := by
    induction n with
    | zero => exact hq
    | succ n hn =>
      by_cases h : n < j
      · apply step _ (by omega)
        rwa [show j-(n+1)+1 = j-n by omega]
      · rwa [show j-(n+1) = j-n by omega]
  have h := hall j
  rw [Nat.sub_self] at h
  exact fun z hz => h z hz (by simp)

/-- Min–max and the weak eigenfunction equations, including multiple roots.
If the diagonal bound is attained at an earlier index, use the lower
bound already proved there, which also handles spectral ties. -/
theorem spectral (hb : Modes U b) (j : ℕ) : Lower U b j ∧ Eigen U b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hl := lowerStep hb ih
    exact ⟨hl, eigenStep hb ih hl⟩

end UpperTrial

end Drum
end
