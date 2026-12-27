-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialSmoothDecay
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

open scoped FourierTransform

namespace Interior

/-! Inversion almost everywhere and the local representative. -/

private theorem flip {g h : Euc d → ℂ} (hg : Integrable g) (hh : Integrable h) :
    (∫ x, 𝓕 g x • h x) = ∫ x, g x • 𝓕 h x := by
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euc d))
    (μ := (volume : Measure (Euc d))) (ν := (volume : Measure (Euc d)))
    Real.continuous_fourierChar continuous_inner hg hh
  rw [flip_innerₗ] at he
  exact he

/-- Dualize inversion on smooth test functions. This version needs no
pointwise continuity of the function being reconstructed. -/
theorem inversion {g : Euc d → ℂ} (hg : Integrable g) (hF : Integrable (𝓕 g))
    (hc : Continuous (𝓕⁻ (𝓕 g))) :
    g =ᵐ[volume] 𝓕⁻ (𝓕 g) := by
  refine ae_eq_of_integral_contDiff_smul_eq hg.locallyIntegrable hc.locallyIntegrable ?_
  intro v hv hs
  let G : SchwartzMap (Euc d) ℂ :=
    (hs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hv)
  have hG : ∀ x, G x = ((v x : ℝ) : ℂ) := fun _ => rfl
  have h₁ := flip (𝓕⁻ G : SchwartzMap (Euc d) ℂ).integrable hg
  rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg] at h₁
  have h₂ : Integrable (fun x => G (-x)) := G.integrable.comp_neg
  have h₃ := h₁.trans (flip h₂ hF)
  calc
    _ = ∫ x, G x • g x := by simp only [hG, Complex.real_smul, smul_eq_mul]
    _ = ∫ x, G (-x) • 𝓕 (𝓕 g) x := h₃
    _ = _ := by
      conv_rhs => rw [← integral_neg_eq_self]
      simp only [Real.fourierInv_eq_fourier_neg, neg_neg, hG, Complex.real_smul, smul_eq_mul]

variable {f : Euc d → ℝ} {a : ℝ}

/-- At each interior point a smooth function on the whole ambient space
agrees almost everywhere with the solution in a neighborhood. -/
theorem local_smooth (hU : IsOpen U) (hf : LocallyIntegrable f volume)
    (he : WeakHelmholtz U a f) {x : Euc d} (hx : x ∈ U) :
    ∃ (O : Set (Euc d)) (g : Euc d → ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      ContDiff ℝ ∞ g ∧ f =ᵐ[volume.restrict O] g := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let v := Complex.ofRealCLM ∘ (b : Euc d → ℝ)
  have hv : Cut U v := by
    refine ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM),
      (tsupport_comp_subset (map_zero Complex.ofRealCLM) b).trans ?_⟩
    rw [b.tsupport_eq]
    exact hsub
  have hF : Integrable (𝓕 (loc f v)) := by
    have hc : Continuous (𝓕 (loc f v)) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc d)) Real.continuous_fourierChar
        continuous_inner (hv.int hf)
    apply (integrable_norm_iff hc.aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using! moments hf he hv 0
  have hs := smooth_inverse hf he hv
  have hae := inversion (hv.int hf) hF hs.continuous
  refine ⟨Metric.ball x b.rIn, Complex.reCLM ∘ 𝓕⁻ (𝓕 (loc f v)),
    Metric.isOpen_ball, Metric.mem_ball_self b.rIn_pos,
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      b.rIn_lt_rOut.le)).trans hsub, Complex.reCLM.contDiff.comp hs, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem Metric.isOpen_ball.measurableSet]
    with y hy hyb
  have hb := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb)
  rw [Function.comp_apply, ← hy]
  simp [loc, v, hb, Complex.real_smul]

end Interior

end UpperTrial

end Drum
end
