-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Phase
open Real

def wall (k : ℕ) : ℝ := π + 2 * π * k
def AtWall (x : ℝ) : Prop := ∃ k : ℕ, x = wall k

/-- One branch cannot wind through more distinct odd half turns than the
number of negative parameters on which it reaches those levels. No
monotonicity or simple-crossing assumption is needed. -/
theorem branch_bound {a : ℝ} (ha : a < 0) (θ : ℝ → ℝ)
    (hc : ContinuousOn θ (Icc a 0)) (h0 : θ a < π)
    (S : Finset ℝ) (hs : ∀ z ∈ Ico a 0, AtWall (θ z) → z ∈ S) :
    θ 0 ≤ π + 2 * π * ((S.filter fun z => AtWall (θ z)).card : ℝ) := by
  let F := S.filter fun z => AtWall (θ z)
  by_contra! hlt
  have hw : ∀ k : Fin (F.card + 1), ∃ z : {z // z ∈ F}, θ z.val = wall k.val := by
    intro k
    have hek : wall k.val < θ 0 := by
      have hk : (k.val : ℝ) ≤ F.card := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk
        (by positivity : 0 ≤ 2 * π))) hlt
    have hb : θ a ≤ wall k.val :=
      h0.le.trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc ha.le hc (show wall k.val ∈ Icc (θ a) (θ 0)
      from ⟨hb, hek.le⟩)
    have hz' : z < 0 := lt_of_le_of_ne hz.2 (fun h => hek.ne (he.symm.trans (congrArg θ h)))
    have hw' : AtWall (θ z) := ⟨k.val, he⟩
    exact ⟨⟨z, Finset.mem_filter.mpr ⟨hs z ⟨hz.1,hz'⟩ hw', hw'⟩⟩, he⟩
  choose f hf using hw
  have hinj : Function.Injective f := by
    intro i j hij
    have he := (hf i).symm.trans ((congrArg (fun x : {z // z ∈ F} => θ x.val) hij).trans (hf j))
    have he' := mul_left_cancel₀ (by positivity : (2:ℝ) * π ≠ 0) (add_left_cancel he)
    exact Fin.ext (Nat.cast_injective he')
  have hbad := Fintype.card_le_of_injective f hinj
  simpa using hbad

/-- Count the total phase on the negative side. At simultaneous crossings
each branch consumes one dimension of the same eigenspace. -/
theorem turn_bound {m n : ℕ} {a : ℝ} (ha : a < 0) (θ : Fin m → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (θ i) (Icc a 0)) (h0 : ∀ i, θ i a < π)
    (μ : Fin n → ℝ)
    (hmult : ∀ z ∈ Ico a 0,
      (Finset.univ.filter fun i => AtWall (θ i z)).card ≤
      (Finset.univ.filter fun j => μ j = z).card) :
    (∑ i, θ i 0) / 2 ≤ (m : ℝ) * π / 2 + π * n := by
  let S := (Finset.univ.image μ).filter (fun z => z ∈ Ico a 0)
  have hs (i) (z) (hz : z ∈ Ico a 0) (hw : AtWall (θ i z)) : z ∈ S := by
    have hp := Finset.card_pos.mpr (show (Finset.univ.filter fun i => AtWall (θ i z)).Nonempty
      from ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le hp (hmult z hz))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_filter.mp hj⟩,hz⟩
  let N (i : Fin m) := (S.filter fun z => AtWall (θ i z)).card
  have hc' {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ x ∈ s, if p x then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ i, N i ≤ n := by
    calc
      ∑ i, N i = ∑ z ∈ S, (Finset.univ.filter fun i => AtWall (θ i z)).card := by
        simp only [N, hc']
        exact Finset.sum_comm
      _ ≤ ∑ z ∈ S, (Finset.univ.filter fun j => μ j = z).card :=
        Finset.sum_le_sum fun z hz => hmult z (Finset.mem_filter.mp hz).2
      _ ≤ ∑ _ : Fin n, 1 := by
        simp only [hc']
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_ite_eq]
        split <;> simp
      _ = n := by simp
  have hsum' : (∑ i, (N i : ℝ)) ≤ n := by exact_mod_cast hsum
  have hθ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    branch_bound ha (θ i) (hc i) (h0 i) S (hs i)
  change ∑ i, θ i 0 ≤ ∑ i, (π + 2 * π * (N i : ℝ)) at hθ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hθ
  linarith only [hθ, mul_le_mul_of_nonneg_left hsum' pi_pos.le]

variable {m n : ℕ}
open scoped Matrix

abbrev CVec (m : ℕ) := Fin m → ℂ
abbrev CMat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def liftMat (R : Mat m) : CMat m := R.map Complex.ofReal

/-- Fundamental Neumann solution in position and momentum coordinates. -/
def Evolves (L : ℝ → Mat m) (b : ℝ) (X Y : ℝ → ℝ → Mat m) : Prop :=
  ∀ z : ℝ, X z 0 = 1 ∧ Y z 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) b,
    HasDerivAt (X z) (Y z t) t ∧
    HasDerivAt (Y z) (-((L t + z • (1 : Mat m)) * X z t)) t

/-- The two coordinates in the unitary phase construction. -/
def waveCoord (R X Y : Mat m) (sign : ℂ) : CMat m :=
  liftMat (R⁻¹ * Y) + sign • liftMat (R * X)

def Cayley (R X Y : Mat m) (W : CMat m) : Prop :=
  W.conjTranspose * W = 1 ∧ W * waveCoord R X Y (-Complex.I) = waveCoord R X Y Complex.I

/-- A diagonalization of the terminal unitary, with each eigenvector written
in the negative coordinate of a linearly independent initial position. -/
def Terminal (R X Y : Mat m) (W : CMat m) (θ : Fin m → ℝ) : Prop :=
  ∃ v : Fin m → CVec m, LinearIndependent ℂ v ∧ ∀ i,
    W *ᵥ (waveCoord R X Y (-Complex.I) *ᵥ v i) =
      Complex.exp ((θ i : ℂ) * Complex.I) • (waveCoord R X Y (-Complex.I) *ᵥ v i)

def nullity (R Y : Mat m) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (liftMat (R⁻¹ * Y)).mulVecLin)

theorem exp_at_wall {x : ℝ} (hx : AtWall x) :
    Complex.exp ((x : ℂ) * Complex.I) = -1 := by
  obtain ⟨k, rfl⟩ := hx
  unfold wall
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    show 2 * (π:ℂ) * k * Complex.I = (k:ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Every branch crossing −1 supplies an independent Neumann solution,
including when more than one branch crosses at the same energy. -/
theorem wall_multiplicity {R X Y : Mat m} {W : CMat m} {θ : Fin m → ℝ}
    (hw : Cayley R X Y W) (ht : Terminal R X Y W θ) :
    (Finset.univ.filter fun i => AtWall (θ i)).card ≤ nullity R Y := by
  obtain ⟨v, hv, hm⟩ := ht
  let A := liftMat (R⁻¹ * Y)
  let S := Finset.univ.filter fun i => AtWall (θ i)
  have hn (i : S) : v i.val ∈ LinearMap.ker A.mulVecLin := by
    have he := hm i.val
    rw [Matrix.mulVec_mulVec, hw.2, exp_at_wall (Finset.mem_filter.mp i.property).2,
      neg_smul, one_smul] at he
    have hz : (waveCoord R X Y Complex.I + waveCoord R X Y (-Complex.I)) *ᵥ v i.val = 0 := by
      rw [Matrix.add_mulVec, he, neg_add_cancel]
    have heq : waveCoord R X Y Complex.I + waveCoord R X Y (-Complex.I) = A + A := by
      unfold waveCoord A
      rw [neg_smul]
      abel
    rw [heq, Matrix.add_mulVec, ← two_smul ℂ] at hz
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  let f (i : S) : LinearMap.ker A.mulVecLin := ⟨v i.val, hn i⟩
  have hi : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp (LinearMap.ker A.mulVecLin).subtype
    exact hv.comp (fun i : S => i.val) Subtype.val_injective
  change S.card ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin)
  have hcard := hi.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  exact hcard

end Phase

end Drum
end
