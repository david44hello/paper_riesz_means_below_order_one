-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ProjectionFrame
public import Drum.Defs.Trial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-! ## The min–max bound extends from smooth tests to the closed form

For any j+1 vectors, choose coefficients on the unit sphere whose
combination has Rayleigh quotient at least the j-th min–max value.
The combination may be zero. This version passes to the form closure
without a prior linear independence estimate. -/

theorem coreBound {j : ℕ} {r : ℝ} (V : Submodule ℝ (Euc d → ℝ))
    (hV : V ≤ testFunctions U) (hdim : Module.finrank ℝ V = j + 1)
    (h : ∀ v ∈ V, energy v ≤ r * mass v) : dirichletEig0 U j ≤ r := by
  unfold dirichletEig0
  refine csInf_le ?_ ⟨V, hV, hdim, h⟩
  refine ⟨0, ?_⟩
  rintro s ⟨W, hW, hr, hs⟩
  have hne : W ≠ ⊥ := by
    intro he
    rw [he] at hr
    simp at hr
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hp := coreMassPos (hW hw) hw0
  exact nonneg_of_mul_nonneg_left ((energy_nonneg w).trans (hs w hw)) hp

theorem coreDirection {j : ℕ} (L : (Fin (j+1) → ℝ) →ₗ[ℝ] testFunctions U)
    {r : ℝ} (hr : r < dirichletEig0 U j) :
    ∃ x : Fin (j+1) → ℝ, ‖x‖ = 1 ∧
      (1+r) * ‖low (liftCore U (L x))‖ ^ 2 ≤ ‖liftCore U (L x)‖ ^ 2 := by
  have hex : ∃ y, y ≠ 0 ∧ r * mass (L y).val ≤ energy (L y).val := by
    by_contra! h
    let F := (testFunctions U).subtype.comp L
    have hinj : Function.Injective F := by
      apply (injective_iff_map_eq_zero F).mpr
      intro y hy
      by_contra hy0
      have ht := h y hy0
      change (L y).val = 0 at hy
      rw [hy, show mass (0 : Euc d → ℝ) = 0 by simp [mass], mul_zero] at ht
      exact (energy_nonneg _).not_gt ht
    have hdim : Module.finrank ℝ (LinearMap.range F) = j + 1 := by
      rw [LinearMap.finrank_range_of_inj hinj]
      simp
    apply hr.not_ge
    apply coreBound (LinearMap.range F) _ hdim
    · rintro _ ⟨y, rfl⟩
      by_cases hy : y = 0
      · simp [hy, mass, energy, gradSq, pd]
      · exact (h y hy).le
    · rintro _ ⟨y, rfl⟩
      exact (L y).property
  obtain ⟨y, hy, he⟩ := hex
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · have hlo (z : H d) (c : ℝ) : low (c • z) = c • low z := (lowL d).map_smul c z
    rw [map_smul, map_smul, hlo, norm_smul, norm_smul, mul_pow, mul_pow, liftMass, liftNorm,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem formDirection {j : ℕ} (v : Fin (j+1) → H d)
    (hv : ∀ i, v i ∈ form U) :
    ∃ x : Fin (j+1) → ℝ, ‖x‖ = 1 ∧
      (1 + dirichletEig0 U j) * ‖low (∑ i, x i • v i)‖ ^ 2 ≤ ‖∑ i, x i • v i‖ ^ 2 := by
  choose w hw using fun i => formSeq (hv i)
  let L (n : ℕ) : (Fin (j+1) → ℝ) →ₗ[ℝ] testFunctions U :=
    ∑ i, (LinearMap.proj i).smulRight (w i n)
  let r (n : ℕ) := dirichletEig0 U j - 1 / ((n:ℝ)+1)
  have hr (n) : r n < dirichletEig0 U j := sub_lt_self _ (by positivity)
  have ht : Tendsto r atTop (𝓝 (dirichletEig0 U j)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := dirichletEig0 U j)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hx hbound using fun n => coreDirection (L n) (hr n)
  have hx' (n) : x n ∈ Metric.sphere (0 : Fin (j+1) → ℝ) 1 := by
    simpa [Metric.mem_sphere] using hx n
  obtain ⟨y, hy, a, ha, hl⟩ := (isCompact_sphere (0 : Fin (j+1) → ℝ) 1).tendsto_subseq hx'
  refine ⟨y, by simpa [Metric.mem_sphere] using hy, ?_⟩
  have hm : Tendsto (fun n => liftCore U (L (a n) (x (a n)))) atTop
      (𝓝 (∑ i, y i • v i)) := by
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul]
    exact tendsto_finsetSum _ fun i _ =>
      (tendsto_pi_nhds.mp hl i).smul ((hw i).comp ha.tendsto_atTop)
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.add (ht.comp ha.tendsto_atTop)).mul
      (((lowCont.tendsto _).comp hm).norm.pow 2)) (hm.norm.pow 2)
    (Eventually.of_forall fun n => hbound (a n))

end UpperTrial

end Drum
end
