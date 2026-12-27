-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify volume and the ordinary Laplacian and check the Gaussian initial data.
module
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public noncomputable section
open Bundle Filter Function InnerProductSpace Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology Convolution

namespace HeatDomain
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

scoped instance flatContinuous (d : ℕ) :
    IsContinuousRiemannianBundle (Space d) (fun x : Space d => TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 d) (n := ∞)

theorem flat_volume (d : ℕ) : riemannianVolume (𝓡 d) (Space d) = volume :=
  TauCeti.riemannianVolume_eq_volume

variable {d : ℕ}

theorem gaussian_smooth :
    ContMDiffOn (((𝓡 d).prod (𝓡 d)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : (Space d × Space d) × ℝ => heatKernel p.2 (p.1.1 - p.1.2))
      ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)) := by
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]
  intro p hp
  let g : (Space d × Space d) × ℝ → ℝ × Space d := fun r => (r.2, r.1.1 - r.1.2)
  have hg : ContDiff ℝ ∞ g := contDiff_snd.prodMk (contDiff_fst.fst.sub contDiff_fst.snd)
  exact ((contDiffAt_heatKernel_uncurry (p := g p) (k := ∞) hp.2).comp p
    hg.contDiffAt).contDiffWithinAt

theorem gaussian_pde (x y : Space d) (t : ℝ) (ht : 0 < t) :
    deriv (fun s => heatKernel s (x - y)) t =
      laplaceBeltrami (𝓡 d) (fun z => heatKernel t (z - y)) x := by
  have hs : ContDiff ℝ 2 (fun z : Space d => heatKernel t (z - y)) :=
    (contDiff_heatKernel t).comp (contDiff_id.sub contDiff_const)
  rw [(hasDerivAt_heatKernel ht (x - y)).deriv, laplaceBeltrami_eq_laplacian hs x]
  simpa only [sub_eq_add_neg, Function.comp_apply] using
    (congrFun (laplacian_comp_add_right (heatKernel t : Space d → ℝ) (-y)) x).symm

theorem gaussian_initial (x : Space d) (φ : Space d → ℝ) (hs : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∫ y, heatKernel t (x - y) * φ y ∂riemannianVolume (𝓡 d) (Space d))
      (𝓝[>] 0) (𝓝 (φ x)) := by
  rw [flat_volume]
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hs.continuous.continuousOn
  have hb : ∀ᵐ y, ‖φ y‖ ≤ max B 0 := Eventually.of_forall fun y => by
    by_cases hy : y ∈ tsupport φ
    · exact (hB y hy).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact le_max_right _ _
  have hi := tendsto_heatKernel_convolution hs.continuous.aestronglyMeasurable hb
    (hs.continuous.continuousAt (x := x))
  have ht : Tendsto (fun t : ℝ => (t, x)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine (hi.comp ht).congr' (Eventually.of_forall fun t => ?_)
  change (heatKernel t ⋆ φ) x = _
  rw [MeasureTheory.convolution_lsmul_swap]
  simp only [smul_eq_mul]

end HeatDomain
