-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.AnglesCayley

@[expose] public section
open Set Filter Topology
open scoped Matrix
noncomputable section
namespace Drum.Phase
open Classical Real

set_option autoImplicit false

variable {m : ℕ}

theorem roots_of_eigenbasis {A : CMat m} {w : Fin m → CVec m}
    (hw : LinearIndependent ℂ w) {c : Fin m → ℂ} (he : ∀ i, A *ᵥ w i = c i • w i) :
    A.charpoly.roots = Finset.univ.val.map c := by
  let P : CMat m := Matrix.of fun i j => w j i
  have hP : P.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det P).mp (Matrix.linearIndependent_col_iff_isUnit.mp hw)).ne_zero
  have hmul : A * P = P * Matrix.diagonal c := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (A *ᵥ w j) i = w j i * c j
    rw [he, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP hmul, Matrix.charpoly_diagonal,
    Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem match_labels {c d : Fin m → ℂ}
    (h : Finset.univ.val.map c = Finset.univ.val.map d) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, d (σ i) = c i := by
  have hcard (z : ℂ) : Fintype.card {i // c i = z} = Fintype.card {i // d i = z} := by
    have he := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at he
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := z)] at he
    exact he
  let e (z : ℂ) : {i // c i = z} ≃ {i // d i = z} := Fintype.equivOfCardEq (hcard z)
  refine ⟨((Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv d), fun i => ?_⟩
  exact (e (c i) ⟨i, rfl⟩).property

/-- At a common endpoint, equality of the root multisets permits a single
permutation of the labels on the whole second interval. -/
private theorem join_labels {x y z : ℝ} {A : ℝ → CMat m}
    (hxy : x ≤ y) (hyz : y ≤ z) (h₁ : HasEigenlabels A (Icc x y))
    (h₂ : HasEigenlabels A (Icc y z)) : HasEigenlabels A (Icc x z) := by
  obtain ⟨c, hc, hw⟩ := h₁
  obtain ⟨d, hd, hv⟩ := h₂
  obtain ⟨w, hi, he⟩ := hw y (right_mem_Icc.mpr hxy)
  obtain ⟨v, hj, hf⟩ := hv y (left_mem_Icc.mpr hyz)
  obtain ⟨σ, hσ⟩ := match_labels
    ((roots_of_eigenbasis hi (c := fun i => c i y) he).symm.trans
      (roots_of_eigenbasis hj (c := fun i => d i y) hf))
  let g (i : Fin m) (t : ℝ) := if t ≤ y then c i t else d (σ i) t
  have hg₁ (i) : EqOn (g i) (c i) (Icc x y) := fun _ ht => ite_eq_left ht.2
  have hg₂ (i) : EqOn (g i) (d (σ i)) (Icc y z) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (ite_eq_left le_rfl).trans (hσ i).symm
    · exact ite_eq_right h.not_ge
  refine ⟨g, fun i => ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hxy hyz]
    exact ((hc i).congr (hg₁ i)).union_of_isClosed ((hd (σ i)).congr (hg₂ i))
      isClosed_Icc isClosed_Icc
  · intro t ht
    rcases le_total t y with h | h
    · obtain ⟨w, hi, he⟩ := hw t ⟨ht.1, h⟩
      exact ⟨w, hi, fun i => by rw [hg₁ i ⟨ht.1, h⟩, he]⟩
    · obtain ⟨v, hj, hf⟩ := hv t ⟨h, ht.2⟩
      exact ⟨v ∘ σ, hj.comp σ σ.injective, fun i => by
        rw [Function.comp_apply, hg₂ i ⟨h, ht.2⟩, hf]⟩

private theorem exists_cut (A : CMat m) :
    ∃ u : ℂ, u * star u = 1 ∧ IsUnit (u • (1 : CMat m) - A).det := by
  let f (t : ℝ) : ℂ := Circle.exp t
  have hi : InjOn f (Icc 0 π) := by
    intro x hx y hy he
    exact Circle.exp_injOn_Icc (show π - 0 < 2 * π by linarith [pi_pos]) hx hy (Circle.ext he)
  obtain ⟨u, ⟨t, ht, rfl⟩, hu⟩ := ((Icc_infinite pi_pos).image hi).exists_notMem_finite
    (show (spectrum ℂ A).Finite from A.finite_spectrum)
  refine ⟨f t, ?_, (Matrix.isUnit_iff_isUnit_det _).mp ?_⟩
  · have h : ‖f t‖ = 1 := Circle.norm_coe _
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, h]
    simp
  · simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hu

/-- Continuous labelling for a path of complex unitary matrices. Each point
has a spectral cut which stays valid on a neighborhood. Subdivide the path
into intervals with fixed cuts and match multiplicities at the joins. -/
theorem hasEigenlabels_unitary {x y : ℝ} (hxy : x ≤ y) (A : ℝ → CMat m)
    (hc : ContinuousOn A (Icc x y)) (ha : ∀ t ∈ Icc x y, (A t)ᴴ * A t = 1) :
    HasEigenlabels A (Icc x y) := by
  let U := {u : ℂ // u * star u = 1}
  let V (u : U) := {t : Icc x y | (u.val • (1 : CMat m) - A t).det ≠ 0}
  have hop (u : U) : IsOpen (V u) := by
    have h : Continuous (fun t : Icc x y => A t) := continuousOn_iff_continuous_domRestrict.mp hc
    exact isOpen_ne_fun ((continuous_const.sub h).matrix_det) continuous_const
  have hcover : univ ⊆ ⋃ u, V u := by
    intro t _
    obtain ⟨u, hu, hp⟩ := exists_cut (A t)
    exact mem_iUnion.mpr ⟨⟨u, hu⟩, hp.ne_zero⟩
  obtain ⟨t, ht, hmono, ⟨N, hN⟩, hpiece⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hxy hop hcover
  have hloc (n : ℕ) : HasEigenlabels A (Icc (t n).val (t (n + 1)).val) := by
    obtain ⟨u, hsub⟩ := hpiece n
    have hs : Icc (t n).val (t (n + 1)).val ⊆ Icc x y :=
      Icc_subset_Icc (t n).property.1 (t (n + 1)).property.2
    refine hasEigenlabels_of_cut (hc.mono hs) (fun s h => ha s (hs h)) u.property ?_
    intro s h
    exact isUnit_iff_ne_zero.mpr (hsub (a := ⟨s, hs h⟩) ⟨h.1, h.2⟩)
  have hall (n : ℕ) : HasEigenlabels A (Icc x (t (n + 1)).val) := by
    induction n with
    | zero =>
      have h := hloc 0
      rw [ht] at h
      exact h
    | succ n ih =>
      exact join_labels (t (n + 1)).property.1 (hmono (Nat.le_succ (n + 1))) ih (hloc (n + 1))
  have h := hall N
  rw [hN (N + 1) (Nat.le_succ N)] at h
  exact h

end Drum.Phase
end
