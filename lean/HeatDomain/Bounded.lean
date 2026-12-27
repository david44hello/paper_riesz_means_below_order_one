-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Bounded open sets, with empty sections and zero extension allowed.
module
public import HeatDomain.Flat
public import HeatDomain.Compose
public import PaperLib.Geometry.Riemannian.HeatKernel.DomainKernelProperties

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

variable (U) in
/-- Nonempty bounded open set in positive dimension. -/
structure RegularData : Prop where
  dim : 1 ≤ d
  isOpen : IsOpen U
  bounded : IsBounded U
  nonempty : U.Nonempty

namespace RegularData
def opens (h : RegularData U) : Opens (Space d) := ⟨U, h.isOpen⟩

theorem rank (h : RegularData U) : 1 ≤ Module.finrank ℝ (Space d) := by
  simpa only [Space, finrank_euclideanSpace_fin] using h.dim

theorem compact (h : RegularData U) : IsCompact (closure U) :=
  h.bounded.isCompact_closure
end RegularData

open Classical in
/-- A bounded stage. Empty slices give zero by construction. -/
def stage (U : Set (Space d)) (t : ℝ) (x y : Space d) : ℝ :=
  if h : RegularData U then
    domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact x y t
  else 0

theorem stage_eq (h : RegularData U) (t : ℝ) (x y : Space d) :
    stage U t x y = domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact x y t :=
  dite_eq_left h

theorem stage_zero (h : ¬ RegularData U) (t : ℝ) (x y : Space d) : stage U t x y = 0 :=
  dite_eq_right h

theorem stage_nonneg (U : Set (Space d)) (t : ℝ) (x y : Space d) : 0 ≤ stage U t x y := by
  by_cases h : RegularData U
  · rw [stage_eq h]
    exact domainHeatKernel_nonneg (𝓡 d) h.rank h.opens h.nonempty h.compact x y t
  rw [stage_zero h]

theorem stage_symm (U : Set (Space d)) (t : ℝ) (x y : Space d) :
    stage U t x y = stage U t y x := by
  by_cases h : RegularData U
  · rw [stage_eq h, stage_eq h]
    exact domainHeatKernel_symm (𝓡 d) h.rank h.opens h.nonempty h.compact x y t
  rw [stage_zero h, stage_zero h]

theorem stage_supported (hxy : ¬(x ∈ U ∧ y ∈ U ∧ 0 < t)) : stage U t x y = 0 := by
  by_cases h : RegularData U
  · exact (stage_eq h t x y).trans
      (domainHeatKernel_eq_zero_of_not_mem (𝓡 d) h.rank h.opens h.nonempty h.compact hxy)
  exact stage_zero h t x y

theorem stage_mono (ho : IsOpen V) (hb : IsBounded V) (hUV : U ⊆ V) (t : ℝ) (x y : Space d) :
    stage U t x y ≤ stage V t x y := by
  by_cases h : RegularData U
  · have g : RegularData V := ⟨h.dim, ho, hb, h.nonempty.mono hUV⟩
    rw [stage_eq h, stage_eq g]
    exact domainHeatKernel_mono_opens (𝓡 d) h.rank (Ω₁ := h.opens) (Ω₂ := g.opens) hUV
      h.nonempty g.nonempty h.compact g.compact x y t
  rw [stage_zero h]
  exact stage_nonneg _ _ _ _

theorem stage_gaussian (U : Set (Space d)) (ht : 0 < t) (x y : Space d) :
    stage U t x y ≤ heatKernel t (x - y) := by
  by_cases h : RegularData U
  · rw [stage_eq h]
    exact domainHeatKernel_le_of_fundamental_solution (𝓡 d) h.rank h.opens h.nonempty
      h.compact (q := fun a b r => heatKernel r (a - b)) gaussian_smooth
      (fun a b _ hr => heatKernel_pos hr (a - b))
      (fun a b r _ => by rw [← neg_sub b a, heatKernel_neg]) gaussian_pde gaussian_initial x y ht
  rw [stage_zero h]
  exact (heatKernel_pos ht _).le

theorem stage_integrable (U : Set (Space d)) (t : ℝ) (x : Space d) :
    Integrable (stage U t x) := by
  by_cases h : RegularData U
  · have hi := integrable_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact x t
    rw [flat_volume] at hi
    simpa only [funext (stage_eq h t x)] using hi
  rw [funext (stage_zero h t x)]
  exact integrable_zero _ _ _

theorem stage_measurable_diag (U : Set (Space d)) (ht : 0 < t) :
    Measurable (fun x => stage U t x x) := by
  by_cases h : RegularData U
  · have hc := (contMDiffOn_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact).continuousOn
    have hd : ContinuousOn (fun x => stage U t x x) U := by
      simp_rw [stage_eq h]
      exact hc.comp (f := fun x => ((x,x),t))
        ((continuous_id.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun _ hx => ⟨⟨hx,hx⟩,ht⟩)
    have he : U.indicator (fun x => stage U t x x) = fun x => stage U t x x := by
      ext x
      by_cases hx : x ∈ U
      · exact Set.indicator_of_mem hx _
      rw [Set.indicator_of_notMem hx, stage_supported (fun h => hx h.1)]
    rw [← he]
    classical
    exact hd.measurable_piecewise continuous_zero.continuousOn h.isOpen.measurableSet
  simp_rw [stage_zero h]
  exact measurable_const

theorem stage_compose (U : Set (Space d)) (hs : 0 < s) (ht : 0 < t) (x z : Space d) :
    (∫ y, stage U s x y * stage U t y z) = stage U (s + t) x z := by
  by_cases h : RegularData U
  · by_cases hx : x ∈ U
    · by_cases hz : z ∈ U
      · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := U) (fun y hy => by rw [stage_supported (fun hh => hy hh.2.1), zero_mul])]
        have he := integral_domainHeatKernel_mul_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty
          h.compact (x := x) (z := z) hx hz hs ht
        rw [flat_volume] at he
        simp_rw [stage_eq h]
        exact he
      simp_rw [show ∀ y, stage U t y z = 0 from fun _ => stage_supported (fun h => hz h.2.1),
        mul_zero, integral_zero, stage_supported (fun h => hz h.2.1)]
    simp_rw [show ∀ y, stage U s x y = 0 from fun _ => stage_supported (fun h => hx h.1),
      zero_mul, integral_zero, stage_supported (fun h => hx h.1)]
  simp [stage_zero h]

end HeatDomain
