-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialReal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-! ## Completeness in real L² on the open set

First work in an arbitrary real Hilbert space. A vector attaining equality
in Bessel's inequality is orthogonal to the orthogonal complement of the
family. Conversely this orthogonality gives the vector expansion. -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E}

theorem orthoOfParseval (hv : Orthonormal ℝ v) {x z : E}
    (hx : HasSum (fun i => ⟪v i, x⟫ ^ 2) (‖x‖ ^ 2))
    (hz : ∀ i, ⟪v i, z⟫ = 0) : ⟪x, z⟫ = 0 := by
  have hq (t : ℝ) : 0 ≤ ‖z‖ ^ 2 * (t * t) + 2 * ⟪x, z⟫ * t + 0 := by
    have h := hv.tsum_inner_products_le (x + t • z)
    simp only [inner_add_right, real_inner_smul_right, hz, mul_zero, add_zero,
      Real.norm_eq_abs, sq_abs] at h
    rw [hx.tsum_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs] at h
    linarith only [h]
  have ht := discrim_le_zero hq
  simp only [discrim, mul_zero, sub_zero] at ht
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))).resolve_left
    (by norm_num)

theorem projectionSum [CompleteSpace E] (hv : Orthonormal ℝ v) (x : E)
    (hx : ∀ z : E, (∀ i, ⟪v i, z⟫ = 0) → ⟪x, z⟫ = 0) :
    HasSum (fun i => ⟪v i, x⟫ • v i) x := by
  have hs : Summable (fun i => ⟪v i, x⟫ • v i) :=
    (hv.orthogonalFamily.summable_iff_norm_sq_summable (fun i => ⟪v i, x⟫)).mpr
      (hv.inner_products_summable x)
  obtain ⟨y, hy⟩ := hs
  have ho (j : ℕ) : ⟪v j, x-y⟫ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    have h := (innerSL ℝ (v j)).hasSum hy
    refine HasSum.unique ?_ h
    apply (hasSum_ite_eq j ⟪v j, x⟫).congr_fun
    intro i
    rw [map_smul, innerSL_apply_apply, smul_eq_mul, orthonormal_iff_ite.mp hv]
    by_cases he : j = i
    · subst i
      simp
    · simp [he, Ne.symm he]
  have hzero : ⟪x-y, y⟫ = 0 := by
    refine HasSum.unique ((innerSL ℝ (x-y)).hasSum hy) ?_
    apply hasSum_zero.congr_fun
    intro i
    rw [map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm (v i), ho, mul_zero]
  have he : x = y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, hx _ ho, real_inner_comm (x-y), hzero, sub_zero]
  rwa [← he] at hy

end

variable {b : ℕ → H d} {φ : ℕ → Euc d → ℝ} {f g : Euc d → ℝ}

theorem realInnerLp (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫ = l2Inner f g := by
  rw [L2.inner_def, l2Inner]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem realNormLp (hf : MemLp f 2) : ‖hf.toLp f‖ ^ 2 = mass f := by
  rw [← real_inner_self_eq_norm_sq, realInnerLp]
  simp only [l2Inner, mass, sq]

def RealModes.vector (hm : RealModes U b φ) (i : ℕ) : RealSpace d :=
  (hm.rep i).lp.toLp (φ i)

theorem RealModes.orthonormal (hm : RealModes U b φ) : Orthonormal ℝ hm.vector := by
  rw [orthonormal_iff_ite]
  intro i j
  exact (realInnerLp (hm.rep i).lp (hm.rep j).lp).trans (hm.orth_real i j)

/-- A vector orthogonal to the modes vanishes almost everywhere in U. -/
theorem RealModes.vanish (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hm : RealModes U b φ) (z : RealSpace d) (hz : ∀ i, ⟪hm.vector i, z⟫ = 0) :
    ∀ᵐ x, x ∈ U → z x = 0 := by
  apply hU.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp z).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
  intro w hw hc hs
  have hw' : w ∈ testFunctions U := ⟨hw,hc,hs⟩
  have hp : MemLp w 2 := hw.continuous.memLp_of_hasCompactSupport hc
  have h : HasSum (fun i => ⟪hm.vector i, hp.toLp w⟫ ^ 2) (‖hp.toLp w‖ ^ 2) := by
    simp_rw [vector, realInnerLp, realNormLp]
    exact ((hm.expansion hd hU).2 w hw').1
  have he := orthoOfParseval hm.orthonormal h hz
  rw [← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, smul_eq_mul]

/-- Expansion in L² of every real function supported in U. -/
theorem RealModes.sumL2 (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hm : RealModes U b φ) (hf : MemLp f 2) (hs : ∀ x ∉ U, f x = 0) :
    HasSum (fun i => l2Inner (φ i) f • hm.vector i) (hf.toLp f) := by
  have he (i) : l2Inner (φ i) f = ⟪hm.vector i, hf.toLp f⟫ :=
    (realInnerLp (hm.rep i).lp hf).symm
  simp_rw [he]
  refine projectionSum hm.orthonormal _ fun z hz => ?_
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf.coeFn_toLp, hm.vanish hd hU z hz] with x hx hx'
  rw [Pi.zero_apply]
  by_cases h : x ∈ U
  · rw [hx' h, inner_zero_right]
  · rw [hx, hs x h, inner_zero_left]

theorem RealModes.complete (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hm : RealModes U b φ) (hf : MemLp f 2) (hs : ∀ x ∉ U, f x = 0) :
    HasSum (fun i => l2Inner (φ i) f ^ 2) (mass f) := by
  rw [← realNormLp hf, ← real_inner_self_eq_norm_sq]
  apply ((innerSL ℝ (hf.toLp f)).hasSum (hm.sumL2 hd hU hf hs)).congr_fun
  intro i
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm (hm.vector i),
    vector, realInnerLp, sq]

end UpperTrial

end Drum
end
