-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.AnglesHermitian

@[expose] public section
open Set Filter Topology
open scoped Matrix
noncomputable section
namespace Drum.Phase
open Classical Real

set_option autoImplicit false

variable {m : ℕ}

/-- A labelling of the eigenvalues, counted with multiplicity. The eigenbasis
may be chosen independently at each parameter. -/
def HasEigenlabels (A : ℝ → CMat m) (S : Set ℝ) : Prop :=
  ∃ c : Fin m → ℝ → ℂ, (∀ i, ContinuousOn (c i) S) ∧
    ∀ s ∈ S, ∃ w : Fin m → CVec m, LinearIndependent ℂ w ∧
      ∀ i, A s *ᵥ w i = c i s • w i

private def cutTransform (u : ℂ) (A : CMat m) : CMat m :=
  (u • (1 : CMat m) - A)⁻¹ * (Complex.I • (u • (1 : CMat m) + A))

private theorem cutTransform_eq {u : ℂ} {A : CMat m}
    (hp : IsUnit (u • (1 : CMat m) - A).det) :
    (u • (1 : CMat m) - A) * cutTransform u A = Complex.I • (u • (1 : CMat m) + A) :=
  Matrix.mul_nonsing_inv_cancel_left _ _ hp

private theorem cutTransform_hermitian {u : ℂ} (hu : u * star u = 1)
    {A : CMat m} (ha : Aᴴ * A = 1) (hp : IsUnit (u • (1 : CMat m) - A).det) :
    (cutTransform u A).IsHermitian := by
  let U := u • (1 : CMat m)
  let P := U - A
  let Q := Complex.I • (U + A)
  have hU : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [mul_comm, hu, one_smul]
  have ha' : A * Aᴴ = 1 := mul_eq_one_comm.mp ha
  have hPQ : P * Qᴴ = Q * Pᴴ := by
    simp only [P, Q, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg]
    congr 1
    simp only [mul_neg, mul_add, sub_mul, add_mul, mul_sub, hU, ha']
    abel
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr hp
  have hP' : IsUnit Pᴴ := (Matrix.isUnit_conjTranspose P).mpr hP
  have hH : P * cutTransform u A = Q := cutTransform_eq hp
  have hH' := congrArg Matrix.conjTranspose hH
  rw [Matrix.conjTranspose_mul] at hH'
  change (cutTransform u A)ᴴ = cutTransform u A
  apply hP.mul_left_cancel
  apply hP'.mul_right_cancel
  rw [hH, Matrix.mul_assoc, hH', hPQ]

private def undoCut (u : ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ) + Complex.I)⁻¹ * (((r : ℂ) - Complex.I) * u)

private theorem cut_denom_ne (r : ℝ) : (r : ℂ) + Complex.I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private theorem undoCut_eigen {u : ℂ} {A : CMat m}
    (hp : IsUnit (u • (1 : CMat m) - A).det) {v : CVec m} {r : ℝ}
    (he : cutTransform u A *ᵥ v = (r : ℂ) • v) :
    A *ᵥ v = undoCut u r • v := by
  have h := congrArg (fun B : CMat m => B *ᵥ v) (cutTransform_eq hp)
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub, smul_add] at h
  have hs : ((r : ℂ) + Complex.I) • (A *ᵥ v) = (((r : ℂ) - Complex.I) * u) • v := by
    rw [add_smul, ← smul_smul, sub_smul, sub_eq_iff_eq_add.mp h]
    abel
  rw [undoCut, ← smul_smul, ← hs, inv_smul_smul₀ (cut_denom_ne r)]

private theorem cutTransform_continuous {u : ℂ} {T : Type} [TopologicalSpace T]
    {A : T → CMat m} (hc : Continuous A)
    (hp : ∀ x, IsUnit (u • (1 : CMat m) - A x).det) :
    Continuous (fun x => cutTransform u (A x)) := by
  have hi : Continuous (fun x => (u • (1 : CMat m) - A x)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine (continuousAt_matrix_inv _ ?_).comp
      (continuous_const.sub hc).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hp x).ne_zero
  exact hi.mul ((continuous_const.add hc).const_smul Complex.I)

/-- On an interval with a fixed point of the circle outside all spectra,
the Cayley transform is Hermitian. Undoing it gives continuous labels. -/
theorem hasEigenlabels_of_cut {x y : ℝ} {A : ℝ → CMat m}
    (hc : ContinuousOn A (Icc x y)) (ha : ∀ t ∈ Icc x y, (A t)ᴴ * A t = 1)
    {u : ℂ} (hu : u * star u = 1)
    (hp : ∀ t ∈ Icc x y, IsUnit (u • (1 : CMat m) - A t).det) :
    HasEigenlabels A (Icc x y) := by
  let S := Icc x y
  let H (t : S) := cutTransform u (A t)
  have hh (t : S) : (H t).IsHermitian := cutTransform_hermitian hu (ha t t.2) (hp t t.2)
  have hH : Continuous H := cutTransform_continuous
    (continuousOn_iff_continuous_domRestrict.mp hc) (fun t => hp t t.2)
  let d (i : Fin m) (t : S) := undoCut u ((hh t).eigenvalues i)
  have hd (i) : Continuous (d i) := by
    have hr := Complex.continuous_ofReal.comp (continuous_hermitian_labels hH hh i)
    exact ((hr.add continuous_const).inv₀ (fun t => cut_denom_ne _)).mul
      ((hr.sub continuous_const).mul continuous_const)
  let c (i : Fin m) (t : ℝ) := if ht : t ∈ S then d i ⟨t,ht⟩ else 0
  refine ⟨c, fun i => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : S.domRestrict (c i) = d i := funext fun t => dite_eq_left t.2
    rw [he]
    exact hd i
  · intro t ht
    let q : S := ⟨t, ht⟩
    refine ⟨(hh q).eigenvectorUnitary.val.col,
      Matrix.linearIndependent_cols_of_det_ne_zero
        (Matrix.UnitaryGroup.det_isUnit (hh q).eigenvectorUnitary).ne_zero, fun i => ?_⟩
    rw [show c i t = d i q from dite_eq_left ht]
    apply undoCut_eigen (hp t ht)
    have he := (hh q).mulVec_eigenvectorBasis i
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at he
    exact he

end Drum.Phase
end
