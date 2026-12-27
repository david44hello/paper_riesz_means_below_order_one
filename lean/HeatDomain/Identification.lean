-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Transfer the bounded Dirichlet spectrum to the smooth Courant–Fischer formula.
module
public import HeatDomain.Exhaustion
public import HeatDomain.MinMax

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

theorem bound_nonneg {k : ℕ} {m : ℝ} (hm : m ∈ dirichletUpperBounds U k) : 0 ≤ m := by
  obtain ⟨V, hV, hn, hq⟩ := hm
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hp := mass_pos (hV v.property) (fun he => hv (Subtype.ext he))
  have he : 0 ≤ energy v.val :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_left (he.trans (hq v.val v.property)) hp

theorem energy_symm (h : RegularData U) (v w : DomainH10 (𝓡 d) h.opens) :
    DomainH10.dirichletForm v w = DomainH10.dirichletForm w v := by
  rw [DomainH10.dirichletForm_apply, DomainH10.dirichletForm_apply, real_inner_comm v w,
    real_inner_comm (DomainH10.toLp v) (DomainH10.toLp w)]

/-- The weak basis and the test-function infimum agree index by index, including multiplicity. -/
theorem identify (h : RegularData U)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume (𝓡 d) (Space d)).restrict U)))
    (eig : ℕ → ℝ) (u : ℕ → DomainH10 (𝓡 d) h.opens)
    (hm : Monotone eig)
    (hj : ∀ i, DomainH10.toLpRestrict (𝓡 d) h.opens (u i) = b i)
    (he : ∀ i v, DomainH10.dirichletForm (u i) v =
      eig i * ⟪b i, DomainH10.toLpRestrict (𝓡 d) h.opens v⟫_ℝ) (k : ℕ) :
    (dirichletUpperBounds U k).Nonempty ∧ eigenvalue U k = eig k := by
  let J := DomainH10.toLpRestrict (𝓡 d) h.opens
  let B : DomainH10 (𝓡 d) h.opens →L[ℝ] DomainH10 (𝓡 d) h.opens →L[ℝ] ℝ :=
    DomainH10.dirichletForm
  have hupper (m : ℝ) (hm' : eig k < m) : m ∈ dirichletUpperBounds U k := by
    obtain ⟨W, hW, hdim, hq⟩ := exists_upper_subspace_of_denseRange J B b eig u hm hj he
      (embedTests h) (embedTests_dense h) k hm'
    let i := (testFunctions U).subtype
    refine ⟨W.map i, ?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩
      exact v.property
    · exact (W.equivMapOfInjective i (Submodule.subtype_injective _)).finrank_eq.symm.trans hdim
    · rintro _ ⟨v, hv, rfl⟩
      change energy v.val ≤ m * mass v.val
      rw [energy_embed h v, mass_embed h v]
      exact hq v hv
  have hne : (dirichletUpperBounds U k).Nonempty :=
    ⟨eig k + 1, hupper _ (lt_add_one _)⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · exact le_of_forall_gt_imp_ge_of_dense fun m hm' =>
      eigenvalue_le_of_mem (hupper m hm') (fun _ ha => bound_nonneg ha)
  refine le_csInf hne ?_
  rintro m ⟨V, hV, hdim, hq⟩
  let T := (embedTests h).comp (Submodule.inclusion hV)
  obtain ⟨v, hv, hl⟩ := exists_form_lower_of_finrank (J := J) (B := B) (b := b) (u := u)
    (energy_symm h) DomainH10.dirichletForm_self_nonneg hm hj he T hdim
  let w := Submodule.inclusion hV v
  have hv' : w.val ≠ 0 := fun heq => hv (Subtype.ext heq)
  have hpos := mass_pos w.property hv'
  change eig k * ‖DomainH10.toLpRestrict (𝓡 d) h.opens (embedTests h w)‖ ^ 2 ≤
    DomainH10.dirichletForm (embedTests h w) (embedTests h w) at hl
  rw [← mass_embed, ← energy_embed] at hl
  exact le_of_mul_le_mul_right (hl.trans (hq v.val v.property)) hpos

theorem bounded_identification (h : RegularData U) :
    (∀ k, (dirichletUpperBounds U k).Nonempty) ∧
    Monotone (eigenvalue U) ∧ (∀ k, 0 ≤ eigenvalue U k) ∧ Tendsto (eigenvalue U) atTop atTop ∧
    ∀ {t : ℝ}, 0 < t →
      HasSum (fun k => Real.exp (-t * eigenvalue U k)) (diagonalIntegral U t) := by
  obtain ⟨b, eig, u, hm, hn, hi, hj, he, _, hs⟩ := bounded_spectrum h
  have hc := identify h b eig u hm hj he
  refine ⟨fun k => (hc k).1, ?_⟩
  rw [show eigenvalue U = eig from funext fun k => (hc k).2]
  exact ⟨hm, hn, hi, hs⟩

end HeatDomain
