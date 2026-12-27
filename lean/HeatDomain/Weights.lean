-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Use one family of constant-vector coefficients for both heat and resolvent averages.
module
public import HeatDomain.Content
public import HeatDomain.Measure

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

structure Weights (U : Set (Space d)) (W : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ W k
  mass : HasSum W (vol U)
  resolvent : ∀ s : ℝ, 0 < s →
    HasSum (fun k => W k * (1 + s * eigenvalue U k)⁻¹) (recovered U s)
  heat : ∀ t : ℝ, 0 < t →
    HasSum (fun k => W k * Real.exp (-t * eigenvalue U k)) (∫ w, kernelPair U t w)

theorem bounded_weights_of_variation (h : RegularData U)
    (hvar : ∀ s : ℝ, ∀ hs : 0 < s, ∀ e : HilbertOn U,
      ((e : Space d → ℝ) =ᵐ[baseMeasure U] fun _ => 1) →
      recovered U s = (1/s) * ⟪dirichletResolventL2 (𝓡 d) h.opens (one_div_pos.mpr hs) e, e⟫_ℝ) :
    ∃ W, Weights U W := by
  obtain ⟨e, he, hmass⟩ := constant_vector h
  obtain ⟨b, eig, u, _, hm, hn, _, hj, hweak, hr, _⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  have hv : eigenvalue U = eig := funext fun k => (identify h b eig u hm hj hweak k).2
  let W := fun k => ⟪b k,e⟫_ℝ ^ 2
  refine ⟨W, fun k => sq_nonneg _, ?_, ?_, ?_⟩
  · rw [← hmass]
    refine (b.hasSum_inner_mul_inner e e).congr_fun ?_
    intro k
    dsimp only [W]
    erw [real_inner_comm (b k) e, sq]
  · intro s hs
    let ha := one_div_pos.mpr hs
    let R := dirichletResolventL2 (𝓡 d) h.opens ha
    rw [hv, hvar s hs e he]
    refine ((b.hasSum_inner_mul_inner (R e) e).mul_left (1/s)).congr_fun ?_
    intro k
    have hcoeff : ⟪R e, b k⟫_ℝ = (eig k + 1/s)⁻¹ * ⟪b k, e⟫_ℝ := by
      unfold R
      erw [dirichletResolventL2_symm, hr k ha, real_inner_smul_right, real_inner_comm]
    dsimp only [W]
    rw [hcoeff]
    have hident : (1/s) * (eig k + 1/s)⁻¹ = (1 + s * eig k)⁻¹ := by
      have h1 := hn k
      field_simp
      ring
    rw [← hident]
    ring
  · intro t ht
    rw [hv, ← heat_average h ht e he]
    refine (b.hasSum_inner_mul_inner
      (dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact t e) e).congr_fun ?_
    intro k
    dsimp only [W]
    erw [real_inner_comm (b k) _, inner_eigenbasis_dirichletHeatSemigroup
      (𝓡 d) h.rank h.opens h.nonempty h.compact b eig hn hr ht.le e k,
      show -eig k * t = -t * eig k by ring]
    ring

theorem resolution_of_weights (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty)
    (hv : volume U ≠ ⊤) {W : ℕ → ℝ} (hw : Weights U W) :
    (∃ μ, Resolves U μ) ∧
    ∀ t : ℝ, 0 < t → vol U - contentLoss U t = ∫ w, kernelPair U t w := by
  obtain ⟨μ, _, hm, hneg, hint⟩ :=
    exists_spectralMeasure (eigenvalue_nonneg hd ho hne) hw.nonneg hw.mass
  have hμ : Resolves U μ := by
    refine ⟨hm.trans (ENNReal.ofReal_toReal hv), hneg, ?_⟩
    intro s hs
    refine ((hw.resolvent s hs).tsum_eq.symm.trans (hint (fun z => (1 + s * z)⁻¹)
      (by fun_prop) ?_).symm)
    exact fun z hz => ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
  refine ⟨⟨μ, hμ⟩, fun t ht => ?_⟩
  rw [content_of_resolves hv hμ ht]
  refine (hint (fun z => Real.exp (-t * z)) (by fun_prop) ?_).trans (hw.heat t ht).tsum_eq
  exact fun z hz => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hz)⟩

end HeatDomain
