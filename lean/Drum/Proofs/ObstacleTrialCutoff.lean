-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialForm

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {t : ℝ}

/-! A smooth approximation to the positive part of 1 - u². Integrating
a bump in the variable u² enforces the sharp gradient bound at every
stage and retains exact vanishing on the prescribed neighbourhood. -/

def radius (n : ℕ) : ℝ := 1 - (1 / ((n : ℝ) + 1)) / 2

theorem radius_pos (n : ℕ) : 0 < radius n := by
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    simp
  unfold radius
  linarith

theorem radius_lt (n : ℕ) : radius n < 1 := sub_lt_self _ (by positivity)

def bump (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨radius n, 1, radius_pos n, radius_lt n⟩

def profile (n : ℕ) (x : ℝ) : ℝ := ∫ y in x..1, bump n y

theorem bump_zero (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : bump n x = 0 := by
  apply (bump n).zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs]
  exact hx.trans (le_abs_self _)

theorem profile_zero (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : profile n x = 0 := by
  have he : profile n x = ∫ _ in x..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_ge hx] at hy
    exact bump_zero _ hy.1
  rw [he]
  simp

theorem profile_deriv (n : ℕ) (x : ℝ) : HasDerivAt (profile n) (-(bump n x)) x := by
  have he : profile n = fun z => -(∫ y in (1:ℝ)..z, bump n y) :=
    funext fun _ => intervalIntegral.integral_symm _ _
  rw [he]
  have hc := (bump n).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg

theorem profile_smooth (n : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (profile n) := by
  have h : ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) (profile n) := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (profile_deriv n x).differentiableAt, by simp, ?_⟩
    rw [show deriv (profile n) = fun x => -(bump n x) from funext fun x =>
      (profile_deriv n x).deriv]
    exact (bump n).contDiff.neg
  simpa using h

theorem profile_nonneg (n : ℕ) (x : ℝ) : 0 ≤ profile n x := by
  rcases le_total 1 x with hx | hx
  · exact (profile_zero n hx).ge
  rw [profile, intervalIntegral.integral_of_le hx]
  exact integral_nonneg fun _ => (bump n).nonneg

theorem profile_upper (n : ℕ) (x : ℝ) : profile n x ≤ max (1 - x) 0 := by
  rcases le_total 1 x with hx | hx
  · rw [profile_zero n hx]
    exact le_max_right _ _
  have h : profile n x ≤ ∫ _ in x..(1:ℝ), (1:ℝ) := by
    apply intervalIntegral.integral_mono_on hx ((bump n).continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro y _
    exact (bump n).le_one
  exact h.trans (by simp)

theorem profile_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : radius n - x ≤ profile n x := by
  rcases le_total (radius n) x with h | h
  · exact (sub_nonpos.mpr h).trans (profile_nonneg n x)
  have he : (∫ y in x..radius n, bump n y) = ∫ _ in x..radius n, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le h] at hy
    apply (bump n).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hx.trans hy.1)]
    exact hy.2
  have hc := (bump n).continuous
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable x (radius n))
    (hc.intervalIntegrable (radius n) 1)
  rw [he, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsum
  rw [profile, ← hsum]
  exact le_add_of_nonneg_right (profile_nonneg n (radius n))

theorem profile_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => profile n x) atTop (𝓝 (max (1 - x) 0)) := by
  rcases le_total 1 x with he | he
  · simp only [profile_zero _ he, max_eq_right (sub_nonpos.mpr he)]
    exact tendsto_const_nhds
  have hr : Tendsto radius atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    unfold radius
    simpa only [zero_div, sub_zero] using (ht.div_const 2).const_sub 1
  have hl := hr.sub_const x
  rw [← max_eq_left (sub_nonneg.mpr he)] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => profile_lower n hx) (fun n => profile_upper n x)

variable {u : Euc d → ℝ}

def cutoff (n : ℕ) (u : Euc d → ℝ) (x : Euc d) := profile n (u x * u x)
def penalty (u : Euc d → ℝ) (x : Euc d) := 4 * gradSq u x
def limit (u : Euc d → ℝ) (x : Euc d) := max (1 - u x ^ 2) 0

theorem limit_bound (u : Euc d → ℝ) (x : Euc d) : |limit u x| ≤ 1 := by
  rw [limit, abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (sq_nonneg _)) zero_le_one

theorem cutoff_bound (n : ℕ) (u : Euc d → ℝ) (x : Euc d) : |cutoff n u x| ≤ 1 := by
  rw [cutoff, abs_of_nonneg (profile_nonneg _ _)]
  exact (profile_upper _ _).trans (max_le (sub_le_self _ (mul_self_nonneg _)) zero_le_one)

theorem cutoff_limit (u : Euc d → ℝ) (x : Euc d) :
    Tendsto (fun n => cutoff n u x) atTop (𝓝 (limit u x)) := by
  simp only [cutoff, limit, sq]
  exact profile_limit (mul_self_nonneg _)

theorem cutoff_smooth (hu : u ∈ testFunctions univ) (n : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cutoff n u) :=
  (profile_smooth n).comp (hu.1.mul hu.1)

theorem cutoff_pd (hu : u ∈ testFunctions univ) (n : ℕ) (x : Euc d) (i : Fin d) :
    pd i (cutoff n u) x = -(bump n (u x * u x)) *
      (u x * pd i u x + u x * pd i u x) := by
  have h := ((hu.1.differentiable (by simp)) x).hasFDerivAt
  have hd := (profile_deriv n (u x * u x)).comp_hasFDerivAt x (h.mul h)
  change pd i (profile n ∘ (u * u)) x = _
  unfold pd
  rw [hd.fderiv]
  rfl

theorem cutoff_slope (hu : u ∈ testFunctions univ) (n : ℕ) (x : Euc d) :
    gradSq (cutoff n u) x ≤ penalty u x := by
  unfold penalty gradSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [cutoff_pd hu, mul_pow, neg_sq]
  rcases le_total 1 (u x * u x) with h | h
  · rw [bump_zero n h, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hb : bump n (u x * u x) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ bump n (u x * u x) from (bump n).nonneg) (bump n).le_one 2
  refine (mul_le_of_le_one_left (sq_nonneg _) hb).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (pd i u x))]

theorem penalty_mult (hu : u ∈ testFunctions univ) : Mult (penalty u) := by
  have hp (i : Fin d) : Continuous (pd i u) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hu.1.continuous_fderiv (by simp))
  apply Mult.of_compact
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hp i).pow 2)
  · refine HasCompactSupport.intro (show IsCompact (tsupport u) from hu.2.1) fun x hx => ?_
    have he : u =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
    have hd := (he.fderiv (𝕜 := ℝ)).self_of_nhds
    simp [penalty, gradSq, pd, hd]

theorem cutoff_cut (hu : u ∈ testFunctions univ)
    (ho : ∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ u x)
    (n : ℕ) : Cut S (S \ K) (cutoff n u) (penalty u) := by
  refine ⟨cutoff_smooth hu n, cutoff_bound n u, penalty_mult hu, cutoff_slope hu n, ?_⟩
  obtain ⟨O, hO, hsub, huO⟩ := ho
  intro x hx hn
  have hxK : x ∈ K := by by_contra h; exact hn ⟨hx, h⟩
  filter_upwards [hO.mem_nhds (hsub hxK)] with z hz
  exact profile_zero n (one_le_mul_of_one_le_of_one_le (huO z hz) (huO z hz))

end ObstacleTrial
end Drum
end
