-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Crossing

@[expose] public section
open Set Filter Topology
open scoped Matrix
noncomputable section
namespace Drum.Phase
open Classical Real

set_option autoImplicit false

variable {m : ℕ}

private abbrev EnumIdx (m : ℕ) := Fin (Fintype.card (Fin m))

open Polynomial in
private theorem sorted_spectrum_iff {A : CMat m} (hA : A.IsHermitian)
    (d : EnumIdx m → ℝ) :
    hA.eigenvalues₀ = d ↔ Antitone d ∧
      ∀ z : ℂ, (Matrix.scalar (Fin m) z - A).det = ∏ i, (z - (d i : ℂ)) := by
  constructor
  · rintro rfl
    refine ⟨hA.eigenvalues₀_antitone, fun z => ?_⟩
    rw [← Matrix.eval_charpoly, hA.charpoly_eq, Polynomial.eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl
  · rintro ⟨hd, he⟩
    have hpoly : A.charpoly = ∏ i, (X - C (d i : ℂ)) := by
      apply Polynomial.funext
      intro z
      rw [Matrix.eval_charpoly, he, Polynomial.eval_prod]
      simp
    have hroots : A.charpoly.roots = Finset.univ.val.map (fun i => (d i : ℂ)) := by
      rw [hpoly, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    have hreal (r : ℝ) : RCLike.re (r : ℂ) = r := rfl
    simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      hreal, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hd.sortedGE_ofFn

open scoped Matrix.Norms.Operator in
private theorem hermitian_bound {T : Type} [TopologicalSpace T] [CompactSpace T]
    {A : T → CMat m} (hc : Continuous A) (hh : ∀ x, (A x).IsHermitian) :
    ∃ R : ℝ, ∀ x i, |(hh x).eigenvalues₀ i| ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_range hc.norm).bddAbove
  refine ⟨R, fun x i => ?_⟩
  let e : EnumIdx m ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hmem := (hh x).eigenvalues_mem_spectrum_real (e i)
  have he : (hh x).eigenvalues (e i) = (hh x).eigenvalues₀ i :=
    congrArg (hh x).eigenvalues₀ (e.symm_apply_apply i)
  rw [he] at hmem
  rw [← Real.norm_eq_abs]
  exact (spectrum.norm_le_norm_of_mem hmem).trans (hR (mem_range_self x))

/-- The ordered real roots give continuous eigenvalues for a continuous family
of Hermitian matrices over a compact space. A uniform spectral bound makes
the target compact, and the determinant identities describe a closed graph. -/
theorem continuous_hermitian_labels {T : Type} [TopologicalSpace T] [CompactSpace T]
    {A : T → CMat m} (hc : Continuous A) (hh : ∀ x, (A x).IsHermitian) (i : Fin m) :
    Continuous (fun x => (hh x).eigenvalues i) := by
  obtain ⟨R, hR⟩ := hermitian_bound hc hh
  let K : Set (EnumIdx m → ℝ) := Icc (fun _ => -R) (fun _ => R)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : T → K := fun x => ⟨(hh x).eigenvalues₀,
    fun j => (abs_le.mp (hR x j)).1, fun j => (abs_le.mp (hR x j)).2⟩
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    have hgraph : f.graph = {p : T × K | Antitone p.2.val} ∩
        ⋂ z : ℂ, {p : T × K |
          (Matrix.scalar (Fin m) z - A p.1).det = ∏ j, (z - (p.2.val j : ℂ))} := by
      ext ⟨x, d⟩
      simp only [Function.mem_graph, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      rw [Subtype.ext_iff]
      exact sorted_spectrum_iff (hh x) d.val
    rw [hgraph]
    refine (isClosed_antitone.preimage (continuous_subtypeVal.comp continuous_snd)).inter
      (isClosed_iInter fun z => isClosed_eq ?_ ?_)
    · exact (continuous_const.sub (hc.comp continuous_fst)).matrix_det
    · exact continuous_finsetProd _ fun j _ => continuous_const.sub
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp
          (continuous_subtypeVal.comp continuous_snd)))
  exact (continuous_apply ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)).comp
    (continuous_subtypeVal.comp hf)

end Drum.Phase
end
