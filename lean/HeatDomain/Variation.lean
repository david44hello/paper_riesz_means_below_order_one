-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the variational minimum by completing the square in the Dirichlet form.
module
public import HeatDomain.Content

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}
open Set
variable {u : Space d → ℝ}

private theorem inner_self_of_ae
    {f : Lp ℝ 2 ((riemannianVolume (𝓡 d) (Space d)).restrict U)}
    {g : Space d → ℝ}
    (hg : (f : Space d → ℝ) =ᵐ[
      (riemannianVolume (𝓡 d) (Space d)).restrict U] g) :
    ⟪f, f⟫_ℝ = ∫ x in U, g x ^ 2 := by
  rw [L2.inner_def]
  trans ∫ x in U, g x ^ 2 ∂riemannianVolume (𝓡 d) (Space d)
  · refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  · rw [flat_volume]

/-- A continuous functional attaining its minimum on H¹₀ has the
same infimum on the dense smooth test space. -/
private theorem loss_eq_of_minimum
    (h : RegularData U)
    (F : DomainH10 (𝓡 d) h.opens → ℝ)
    (hc : Continuous F)
    (ht : ∀ u : testFunctions U, cost U s u.val = F (embedTests h u))
    (w : DomainH10 (𝓡 d) h.opens)
    (hw : ∀ v, F w ≤ F v) :
    loss U s = F w := by
  let S := cost U s '' (testFunctions U : Set (Space d → ℝ))
  have hne : S.Nonempty :=
    ⟨cost U s 0, 0, (testFunctions U).zero_mem, rfl⟩
  have hlow : ∀ a ∈ S, F w ≤ a := by
    rintro _ ⟨v, hv, rfl⟩
    let u : testFunctions U := ⟨v, hv⟩
    exact (hw (embedTests h u)).trans_eq (ht u).symm
  have hbd : BddBelow S := ⟨F w, hlow⟩

  change sInf S = F w
  refine le_antisymm ?_ (le_csInf hne hlow)

  -- Extend the lower bound for F from the dense test space.
  have hclosed : IsClosed {v | sInf S ≤ F v} :=
    isClosed_le continuous_const hc
  have htest (u : testFunctions U) :
      sInf S ≤ F (embedTests h u) := by
    rw [← ht u]
    exact csInf_le hbd ⟨u.val, u.property, rfl⟩
  exact (embedTests_dense h).induction_on w hclosed htest

/-- Bounded-domain variational identification with the resolvent. -/
theorem bounded_loss_resolvent
    (h : RegularData U) (hs : 0 < s)
    (e : Lp ℝ 2 ((riemannianVolume (𝓡 d) (Space d)).restrict U))
    (he : (e : Space d → ℝ) =ᵐ[
      (riemannianVolume (𝓡 d) (Space d)).restrict U]
      fun _ => (1 : ℝ)) :
    (volume U).toReal - loss U s =
      (1 / s) * ⟪dirichletResolventL2 (𝓡 d) h.opens
        (show 0 < 1 / s by positivity) e, e⟫_ℝ := by
  have hlam : 0 < 1 / s := by positivity
  let J : DomainH10 (𝓡 d) h.opens →L[ℝ] Lp ℝ 2 ((riemannianVolume (𝓡 d) (Space d)).restrict U) :=
    DomainH10.toLpRestrict (𝓡 d) h.opens
  let B := dirichletResolventForm (𝓡 d) h.opens (1 / s)
  let r := dirichletResolventH10 (𝓡 d) h.opens hlam e
  let w := (1 / s) • r
  let F : DomainH10 (𝓡 d) h.opens → ℝ := fun v =>
    ⟪e - J v, e - J v⟫_ℝ + s * DomainH10.dirichletForm v v

  -- Identify the constant term.
  have hvol : ⟪e, e⟫_ℝ = (volume U).toReal := by
    rw [inner_self_of_ae he]
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]

  -- Identify the original cost on the smooth core.
  have hcost (u : testFunctions U) :
      cost U s u.val = F (embedTests h u) := by
    have hu : (J (embedTests h u) : Space d → ℝ) =ᵐ[
        (riemannianVolume (𝓡 d) (Space d)).restrict U] u.val := by
      have hcoe : (testsEquiv h u : Space d → ℝ) = u.val :=
        asSmooth_coe h u
      rw [← hcoe]
      exact DomainH10.toLpRestrict_ofSmoothCompact_ae_eq
        (testsEquiv h u)
    have hdiff :
        ((e - J (embedTests h u) : Lp ℝ 2 _) : Space d → ℝ) =ᵐ[
          (riemannianVolume (𝓡 d) (Space d)).restrict U]
          fun x => 1 - u.val x := by
      filter_upwards [Lp.coeFn_sub e (J (embedTests h u)), he, hu]
        with x hsub hx hux
      rw [hsub, Pi.sub_apply, hx, hux]
    dsimp only [cost, F]
    rw [energy_embed h u, inner_self_of_ae hdiff]

  have hcont : Continuous F := by
    dsimp only [F]
    fun_prop

  have hsymm (v z : DomainH10 (𝓡 d) h.opens) :
      B v z = B z v :=
    dirichletResolventForm_symm (𝓡 d) h.opens (1 / s) v z

  -- The scaled resolvent satisfies the Euler equation for F.
  have hweak (v : DomainH10 (𝓡 d) h.opens) :
      s * B w v = ⟪e, J v⟫_ℝ := by
    rw [hsymm w v]
    dsimp only [w]
    rw [map_smul, smul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hs.ne', one_mul, hsymm v r]
    dsimp only [B]
    rw [dirichletResolventForm_apply]
    exact dirichletForm_add_mul_massForm_dirichletResolventH10
      (𝓡 d) h.opens hlam e v

  -- The shifted form is the quadratic part of F.
  have hdiag (v : DomainH10 (𝓡 d) h.opens) :
      s * B v v =
        s * DomainH10.dirichletForm v v + ⟪J v, J v⟫_ℝ := by
    dsimp only [B, J]
    erw [dirichletResolventForm_apply, mul_add, ← mul_assoc,
      mul_one_div_cancel hs.ne', one_mul,
      DomainH10.massForm_apply, DomainH10.inner_toLpRestrict]

  -- Complete the square.
  have hsquare (v : DomainH10 (𝓡 d) h.opens) :
      F v = (volume U).toReal - ⟪e, J w⟫_ℝ +
        s * B (v - w) (v - w) := by
    calc
      F v = (volume U).toReal - 2 * ⟪e, J v⟫_ℝ +
          s * B v v := by
        have hswap : ⟪J v, e⟫_ℝ = ⟪e, J v⟫_ℝ :=
          real_inner_comm _ _
        dsimp only [F]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hswap, hvol, hdiag v]
        ring
      _ = _ := by
        rw [← hweak v, ← hweak w,
          map_sub (B (v - w)),
          hsymm (v - w) v, hsymm (v - w) w,
          map_sub (B v), map_sub (B w), hsymm v w]
        ring

  -- Evaluate the functional at its minimizer.
  have hw : F w = (volume U).toReal - ⟪e, J w⟫_ℝ := by
    rw [hsquare w, sub_self, map_zero (B 0), mul_zero, add_zero]

  have hmin (v : DomainH10 (𝓡 d) h.opens) : F w ≤ F v := by
    rw [hw, hsquare v, hdiag (v - w)]
    exact le_add_of_nonneg_right
      (add_nonneg
        (mul_nonneg hs.le (DomainH10.dirichletForm_self_nonneg _))
        real_inner_self_nonneg)

  -- Transfer the minimum to the original smooth-test infimum.
  have hloss : loss U s = F w :=
    loss_eq_of_minimum h F hcont hcost w hmin

  erw [hloss, hw, sub_sub_cancel,
    dirichletResolventL2_apply (𝓡 d) h.opens hlam e]
  change ⟪e, J ((1 / s) • r)⟫_ℝ =
    (1 / s) * ⟪J r, e⟫_ℝ
  rw [map_smul, real_inner_smul_right, real_inner_comm]


end HeatDomain
