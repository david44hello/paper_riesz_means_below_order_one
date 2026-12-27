-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.FixedScale

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Nonzero distributional perimeter

Use a compactly supported vector field that is the identity near zero. For
small s > 0 its pullback has integral of divergence asymptotic to s d |U|.
This argument also applies to unbounded sets of finite volume. -/

def divField (φ : Euc d → Euc d) (x : Euc d) : ℝ :=
  ∑ i : Fin d, pd i (fun y => φ y i) x

theorem divField_continuous {φ : Euc d → Euc d} (hφ : ContDiff ℝ 1 φ) :
    Continuous (divField φ) := by
  unfold divField pd
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ 1 (fun x => φ x i) :=
    (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp hφ
  exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem divField_compact {φ : Euc d → Euc d} (hφ : HasCompactSupport φ) :
    HasCompactSupport (divField φ) := by
  have hc (i : Fin d) : HasCompactSupport (pd i (fun y => φ y i)) := by
    have hi : HasCompactSupport (fun x => φ x i) :=
      hφ.comp_left (g := fun y : Euc d => y i) rfl
    exact (hi.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ =>
      L (EuclideanSpace.single i 1)) rfl
  unfold divField
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simpa using! (HasCompactSupport.zero : HasCompactSupport (0 : Euc d → ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hc i).add ih

theorem divField_zero {φ : Euc d → Euc d} (he : φ =ᶠ[𝓝 0] id) :
    divField φ 0 = (d : ℝ) := by
  have hi (i : Fin d) : pd i (fun y => φ y i) 0 = 1 := by
    have ha : (fun y => φ y i) =ᶠ[𝓝 (0 : Euc d)] ⇑(EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) := by
      filter_upwards [he] with y hy
      rw [hy]
      rfl
    unfold pd
    rw [ha.fderiv_eq, ContinuousLinearMap.fderiv]
    change (EuclideanSpace.single i (1 : ℝ)) i = 1
    simp
  simp [divField, hi]

theorem divField_limit (hU : IsFiniteVolOpen U) {φ : Euc d → Euc d}
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (he : φ =ᶠ[𝓝 0] id) :
    Tendsto (fun s : ℝ => ∫ x in U, divField φ (s • x)) (𝓝[>] 0)
      (𝓝 (vol U * (d : ℝ))) := by
  have hc := divField_continuous hφ
  obtain ⟨C, hC⟩ := (divField_compact hk).exists_bound_of_continuous hc
  have hlim (x : Euc d) : Tendsto (fun s : ℝ => divField φ (s • x)) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
    rw [← divField_zero he]
    have hx : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h0.smul_const x
    exact (hc.tendsto _).comp hx
  have hi : (∫ _ : Euc d in U, (d : ℝ)) = vol U * (d : ℝ) := by
    rw [setIntegral_const, smul_eq_mul]; rfl
  rw [← hi]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => hC _)
    (integrableOn_const hU.2.2.ne) (Eventually.of_forall hlim)
  exact (hc.comp ((continuous_const (y := s)).smul continuous_id)).aestronglyMeasurable

theorem perimeter_pos (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hv : variation U < ⊤) :
    0 < (variation U).toReal := by
  let b : ContDiffBump (0 : Euc d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : Euc d → Euc d := fun x => b x • x
  have hc : ContDiff ℝ 1 φ := (b.contDiff (n := 1)).smul contDiff_id
  have hk : HasCompactSupport φ := b.hasCompactSupport.smul_right (f' := id)
  have he : φ =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc d) b.rIn_pos] with x hx
    simp [φ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  have hb (x : Euc d) : ‖φ x‖ ≤ 1 := by
    by_cases hx : 1 ≤ ‖x‖
    · have hz : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
      simp [φ, hz]
    rw [show φ x = b x • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (le_of_not_ge hx)
  have hp : 0 < vol U * d := mul_pos hU.vol_pos (by exact_mod_cast hd)
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hi⟩ := (hs.and ((divField_limit hU hc hk he).eventually (lt_mem_nhds hp))).exists
  let ψ : Euc d → Euc d := fun x => φ (s • x)
  have hc' : ContDiff ℝ 1 ψ := hc.comp ((contDiff_const (c := s)).smul contDiff_id)
  let e : Euc d ≃ₜ Euc d :=
    { toFun := fun x => s • x, invFun := fun x => s⁻¹ • x,
      left_inv := inv_smul_smul₀ hs.ne', right_inv := smul_inv_smul₀ hs.ne',
      continuous_toFun := (continuous_const (y := s)).smul continuous_id,
      continuous_invFun := (continuous_const (y := s⁻¹)).smul continuous_id }
  have hk' : HasCompactSupport ψ := hk.comp_homeomorph e
  have hψ : 0 < ∫ x in U, divField ψ x := by
    have he' (x : Euc d) : divField ψ x = s * divField φ (s • x) := by
      unfold divField
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pd_pull s (fun y => φ y i) i x
    simp_rw [he', integral_const_mul]
    exact mul_pos hs hi
  refine ENNReal.toReal_pos_iff.mpr ⟨?_, hv⟩
  exact (ENNReal.ofReal_pos.mpr hψ).trans_le
    (le_iSup (fun ψ : {φ : Euc d → Euc d // ContDiff ℝ 1 φ ∧
        HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1} => ENNReal.ofReal (∫ x in U, divField ψ.val x))
      ⟨ψ, hc', hk', fun x => hb _⟩)

end Fixed
end Drum
end
