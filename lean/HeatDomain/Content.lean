-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Encode the constant-vector loss, scalar measure and real heat content.
module
public import HeatDomain.Product
public import HeatDomain.Transforms

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

def vol (U : Set (Space d)) : ℝ := (volume U).toReal

def cost (U : Set (Space d)) (s : ℝ) (v : Space d → ℝ) :=
  (∫ x in U, (1 - v x) ^ 2) + s * energy v

def loss (U : Set (Space d)) (s : ℝ) : ℝ :=
  sInf (cost U s '' (testFunctions U : Set (Space d → ℝ)))

def recovered (U : Set (Space d)) (s : ℝ) := vol U - loss U s

def Resolves (U : Set (Space d)) (μ : Measure ℝ) : Prop :=
  μ Set.univ = volume U ∧ μ (Set.Iio 0) = 0 ∧
  ∀ s : ℝ, 0 < s → recovered U s = ∫ z, (1 + s * z)⁻¹ ∂μ

def contentLoss (U : Set (Space d)) (t : ℝ) : ℝ :=
  vol U - ∫ z, Real.exp (-t * z) ∂(Classical.epsilon (Resolves U))

theorem content_of_resolves (hv : volume U ≠ ⊤) {μ : Measure ℝ} (hμ : Resolves U μ) (ht : 0 < t) :
    vol U - contentLoss U t = ∫ z, Real.exp (-t * z) ∂μ := by
  let ν := Classical.epsilon (Resolves U)
  have hν : Resolves U ν := Classical.epsilon_spec ⟨μ, hμ⟩
  have : IsFiniteMeasure μ := ⟨hμ.1.trans_lt (lt_top_iff_ne_top.mpr hv)⟩
  have : IsFiniteMeasure ν := ⟨hν.1.trans_lt (lt_top_iff_ne_top.mpr hv)⟩
  rw [contentLoss, sub_sub_cancel]
  exact integral_exp_eq_of_resolvent_eq hν.2.1 hμ.2.1
    (fun s hs => (hν.2.2 s hs).symm.trans (hμ.2.2 s hs)) ht

abbrev baseMeasure (U : Set (Space d)) :=
  (riemannianVolume (𝓡 d) (Space d)).restrict U

abbrev HilbertOn (U : Set (Space d)) := Lp ℝ 2 (baseMeasure U)

theorem constant_vector (h : RegularData U) :
    ∃ e : HilbertOn U, ((e : Space d → ℝ) =ᵐ[baseMeasure U] fun _ => 1) ∧
      ⟪e,e⟫_ℝ = vol U := by
  have hf : IsFiniteMeasure (baseMeasure U) := by
    unfold baseMeasure
    rw [flat_volume]
    exact ⟨by simpa only [Measure.restrict_apply_univ] using h.bounded.measure_lt_top (μ := volume)⟩
  have hc : MemLp (fun _ => (1:ℝ)) 2 (baseMeasure U) := memLp_const _
  let e := hc.toLp _
  have he : (e : Space d → ℝ) =ᵐ[baseMeasure U] fun _ => 1 := hc.coeFn_toLp
  refine ⟨e, he, ?_⟩
  erw [L2.inner_def]
  calc
    _ = ∫ _ in U, (1:ℝ) ∂riemannianVolume (𝓡 d) (Space d) := by
      refine integral_congr_ae ?_
      filter_upwards [he] with x hx
      simp [hx]
    _ = vol U := by rw [flat_volume, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]; rfl

theorem heat_average (h : RegularData U) (ht : 0 < t)
    (e : HilbertOn U) (he : (e : Space d → ℝ) =ᵐ[baseMeasure U] fun _ => 1) :
    ⟪dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact t e, e⟫_ℝ =
      ∫ w, kernelPair U t w := by
  let μ := riemannianVolume (𝓡 d) (Space d)
  have hi : Integrable (kernelPair U t) (volume.prod volume) :=
    integrable_kernelPair h.isOpen h.bounded.measure_lt_top.ne ht
  refine Eq.trans ?_ (integral_prod _ hi).symm
  erw [L2.inner_def]
  have hz : ∀ x ∉ U, (∫ y, kernelPair U t (x,y)) = 0 := by
    intro x hx
    simp [kernelPair, show ∀ y, kernel U t x y = 0 from fun _ => kernel_supported fun hh => hx hh.1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hm : volume = μ := (flat_volume d).symm
  rw [hm]
  refine integral_congr_ae ?_
  filter_upwards [he, dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel
    (𝓡 d) h.rank h.opens h.nonempty h.compact ht e] with x hx hx'
  dsimp only [kernelPair]
  erw [RCLike.inner_apply, conj_trivial, hx, hx', one_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun y hy => kernel_supported (x := x) (y := y) (t := t) (fun hh => hy hh.2.1))]
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  erw [hy, mul_one, kernel_eq_domain h]

end HeatDomain
