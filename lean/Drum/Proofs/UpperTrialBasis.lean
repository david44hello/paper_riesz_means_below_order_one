-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialModes

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-! ## Completeness in the real form norm -/

variable {b : ℕ → H d}

theorem low_injective_zero {z : H d} (hz : low z = 0) : z = 0 := by
  apply Lp.ext
  filter_upwards [lowEq z, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with p hp h0
  rw [hz, h0] at hp
  rw [h0]
  exact (smul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero (Wpos p).ne')

theorem total (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hb : Modes U b)
    {z : H d} (hz : z ∈ form U) (ho : ∀ i, ⟪b i, z⟫ = 0) : z = 0 := by
  have horth (i : ℕ) : ⟪low (b i), low z⟫ = 0 := by
    have hp : 0 < 1 + dirichletEig0 U i := by linarith [dirichletEig0_nonneg U i]
    exact (mul_eq_zero.mp (((spectral hb i).2 z hz).symm.trans (ho i))).resolve_left hp.ne'
  apply low_injective_zero
  by_contra hne
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  obtain ⟨j, hj⟩ := ((dirichletEig0_tendsto_atTop hd hU).eventually
    (eventually_gt_atTop (‖z‖ ^ 2 / ‖low z‖ ^ 2))).exists
  have he := (spectral hb j).1 z hz fun i _ => horth i
  linarith only [he, hp, (div_lt_iff₀ hp).mp hj]

theorem normMode (hb : Modes U b) (i : ℕ) :
    ‖b i‖ ^ 2 = 1 + dirichletEig0 U i := by
  rw [← real_inner_self_eq_norm_sq, (spectral hb i).2 _ (hb.mem i),
    real_inner_self_eq_norm_sq, hb.unit, mul_one]

theorem normMode_pos (hb : Modes U b) (i : ℕ) : 0 < ‖b i‖ := by
  have h := lowLE (b i)
  nlinarith only [h, norm_nonneg (low (b i)), hb.unit i]

def mode (hb : Modes U b) (i : ℕ) : form U :=
  ⟨‖b i‖⁻¹ • b i, (form U).smul_mem _ (hb.mem i)⟩

theorem modeOrthonormal (hb : Modes U b) : Orthonormal ℝ (mode hb) := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪‖b i‖⁻¹ • b i, ‖b j‖⁻¹ • b j⟫ = _
  split_ifs with h
  · subst j
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg
      (inv_pos.mpr (normMode_pos hb i)).le, inv_mul_cancel₀ (normMode_pos hb i).ne', one_pow]
  · rw [real_inner_smul_left, real_inner_smul_right, (spectral hb i).2 _ (hb.mem j),
      hb.orth i j h, mul_zero, mul_zero, mul_zero]

/-- A real Hilbert basis for the Dirichlet form domain, normalized in
the form norm. The vectors b themselves are normalized in mass. -/
theorem basis (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hb : Modes U b) :
    ∃ B : HilbertBasis ℕ ℝ (form U), ⇑B = mode hb := by
  have hc : CompleteSpace (form U) :=
    (LinearMap.range (liftCore U)).isClosed_topologicalClosure.completeSpace_coe
  have hs : ⊤ ≤ (Submodule.span ℝ (range (mode hb))).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro x _
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hzero : z.val = 0 := by
      apply total hd hU hb z.property
      intro i
      have he := (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span (Set.mem_range_self i))
      change ⟪‖b i‖⁻¹ • b i, z.val⟫ = 0 at he
      rw [real_inner_smul_left] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (normMode_pos hb i).ne')
    rw [show z = 0 from Subtype.ext hzero, inner_zero_left]
  exact ⟨HilbertBasis.mk (modeOrthonormal hb) hs, HilbertBasis.coe_mk _ _⟩

/-- Convergence of the eigenfunction expansion in form norm. -/
theorem sumForm (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hb : Modes U b)
    {z : H d} (hz : z ∈ form U) :
    HasSum (fun i => ⟪low (b i), low z⟫ • b i) z := by
  obtain ⟨B, hB⟩ := basis hd hU hb
  have he := (form U).subtypeL.hasSum (B.hasSum_repr ⟨z,hz⟩)
  apply he.congr_fun
  intro i
  rw [B.repr_apply_apply, hB]
  change _ = ⟪‖b i‖⁻¹ • b i, z⟫ • (‖b i‖⁻¹ • b i)
  rw [smul_smul, real_inner_smul_left, (spectral hb i).2 z hz, ← normMode hb i]
  congr 1
  have hp := (normMode_pos hb i).ne'
  field_simp

/-- Both Parseval identities hold throughout the closed form domain. -/
theorem parseval (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hb : Modes U b)
    {z : H d} (hz : z ∈ form U) :
    HasSum (fun i => ⟪low (b i), low z⟫ ^ 2) (‖low z‖ ^ 2) ∧
    HasSum (fun i => dirichletEig0 U i * ⟪low (b i), low z⟫ ^ 2)
      (‖z‖ ^ 2 - ‖low z‖ ^ 2) := by
  have hs := sumForm hd hU hb hz
  have hm : HasSum (fun i => ⟪low (b i), low z⟫ ^ 2) (‖low z‖ ^ 2) := by
    have h := (innerSL ℝ (low z)).hasSum ((lowL d).hasSum hs)
    rw [← real_inner_self_eq_norm_sq]
    apply h.congr_fun
    intro i
    rw [map_smul, map_smul, innerSL_apply_apply, smul_eq_mul]
    change _ = _ * ⟪low z, low (b i)⟫
    rw [real_inner_comm (low (b i)), sq]
  refine ⟨hm, ?_⟩
  have h := ((innerSL ℝ z).hasSum hs).sub hm
  rw [← real_inner_self_eq_norm_sq]
  apply h.congr_fun
  intro i
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm (b i),
    (spectral hb i).2 z hz]
  ring

end UpperTrial

end Drum
end
