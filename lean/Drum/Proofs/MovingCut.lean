-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingObstacle

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A6 sufficiency on the smooth core. A bounded 1-Lipschitz truncation
of a trial function can be multiplied by a smooth cutoff near a compact
obstacle with an arbitrarily small relative cost. -/

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def guardBump : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def clip (x : ℝ) := ∫ y in (0:ℝ)..x, bump y

theorem clip_deriv (x : ℝ) : HasDerivAt clip (bump x) x :=
  intervalIntegral.integral_hasDerivAt_right (bump.continuous.intervalIntegrable _ _)
    (bump.continuous.stronglyMeasurableAtFilter _ _) bump.continuous.continuousAt

theorem clip_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) clip := by
  have h : ContDiff ℝ ((∞ : WithTop ℕ∞)+1) clip := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (clip_deriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv clip = bump from funext fun x => (clip_deriv x).deriv]
    exact bump.contDiff
  simpa using h

theorem clip_zero : clip 0 = 0 := by simp [clip]

theorem clip_one : clip 1 = 1 := by
  have h : clip 1 = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact bump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
      exact hx.2)
  rw [h]; simp

theorem clip_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, |clip x| ≤ C := by
  have hi : Integrable (fun x => bump x) := bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport
  let C := ∫ x, ‖bump x‖
  have hp : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C+1,by linarith,?_⟩
  intro x
  rw [clip, ← Real.norm_eq_abs]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one : C ≤ C + 1)
  rcases le_total 0 x with h | h
  · rw [intervalIntegral.integral_of_le h]
    exact norm_integral_le_integral_norm _ |>.trans
      (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _))
  · rw [intervalIntegral.integral_of_ge h, norm_neg]
    exact norm_integral_le_integral_norm _ |>.trans
      (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem clip_error (x : ℝ) : |1 - clip x| ≤ |1-x| := by
  conv_lhs => arg 1; lhs; rw [← clip_one]
  unfold clip
  rw [intervalIntegral.integral_interval_sub_left (bump.continuous.intervalIntegrable _ _)
    (bump.continuous.intervalIntegrable _ _), ← Real.norm_eq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := 1) (f := bump) (C := 1)
    (fun t _ => by rw [Real.norm_of_nonneg (bump.nonneg)]; exact bump.le_one)

theorem guard_zero {x : ℝ} (h : 1 ≤ x) : guardBump x = 0 := by
  apply guardBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs]
  exact h.trans (le_abs_self _)

theorem guard_error (x : ℝ) : |1 - guardBump x| ≤ 2*|x| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (guardBump.le_one))]
  rcases le_total |x| (1/2) with hx | hx
  · have h : guardBump x = 1 := guardBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hx)
    rw [h,sub_self]
    positivity
  · linarith [guardBump.nonneg (x := x)]

def prune (v w : Euc d → ℝ) := (clip ∘ v) * (guardBump ∘ w)

variable {v w : Euc d → ℝ} {U O V : Set (Euc d)} {C D : ℝ}

theorem prune_test (hv : v ∈ testFunctions O) (hw : w ∈ testFunctions Set.univ)
    (ho : IsOpen V) (hs : O \ U ⊆ V) (h : ∀ x ∈ V, 1 ≤ w x) :
    prune v w ∈ testFunctions U := by
  refine ⟨(clip_smooth.comp hv.1).mul (guardBump.contDiff.comp hw.1),
    (hv.2.1.comp_left clip_zero).mul_right, ?_⟩
  intro x hx
  have hx' : x ∈ tsupport (clip ∘ v) := tsupport_mul_subset_left hx
  have hxO : x ∈ O := hv.2.2 (show x ∈ tsupport v by
    by_contra hn
    refine (show x ∉ tsupport (clip ∘ v) from ?_) hx'
    rw [notMem_tsupport_iff_eventuallyEq] at hn ⊢
    filter_upwards [hn] with y hy
    exact (congrArg clip hy).trans clip_zero)
  by_contra hn
  refine (show x ∉ tsupport (prune v w) from ?_) hx
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [ho.mem_nhds (hs ⟨hxO,hn⟩)] with y hy
  change clip (v y) * guardBump (w y) = 0
  rw [guard_zero (h y hy), mul_zero]

theorem prune_pd (hv : v ∈ testFunctions O) (hw : w ∈ testFunctions Set.univ)
    (x : Euc d) (i : Fin d) :
    pd i (prune v w) x = clip (v x) * (deriv guardBump (w x) * pd i w x) +
      guardBump (w x) * (bump (v x) * pd i v x) := by
  have h1 := (clip_deriv (v x)).comp_hasFDerivAt x
    ((hv.1.differentiable (by simp)) x).hasFDerivAt
  have h2 := ((guardBump.contDiff (n := 1) |>.differentiable (by norm_num)) (w x)).hasDerivAt
    |>.comp_hasFDerivAt x ((hw.1.differentiable (by simp)) x).hasFDerivAt
  unfold pd prune
  rw [(h1.mul h2).fderiv]
  rfl

theorem young_bound {a b x y t : ℝ} (ht : 0 < t) (ha : |a| ≤ |x|) (hb : |b| ≤ |y|) :
    (a+b)^2 ≤ (1+t)*x^2 + (1+t⁻¹)*y^2 := by
  have hx : a^2 ≤ x^2 := sq_le_sq.mpr ha
  have hy : b^2 ≤ y^2 := sq_le_sq.mpr hb
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+t))
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+t⁻¹)))
  field_simp
  nlinarith [sq_nonneg (t*a-b)]

theorem prune_mass (hc : ∀ y, |clip y| ≤ C) (hd : 2 ≤ D) (x : Euc d) {t : ℝ} (ht : 0 < t) :
    (1 - prune v w x)^2 ≤ (1+t)*(1 - v x)^2 + ((1+t⁻¹)*(C*D)^2)*(w x)^2 := by
  rw [show 1 - prune v w x = (1 - clip (v x)) + clip (v x) * (1 - guardBump (w x)) by
    simp only [prune,Pi.mul_apply,Function.comp_apply]; ring,
    mul_assoc (1+t⁻¹), ← mul_pow]
  refine young_bound ht (clip_error _) ?_
  rw [abs_mul, abs_mul (C * D), abs_mul C, mul_assoc |C|]
  exact mul_le_mul ((hc _).trans (le_abs_self C))
    ((guard_error _).trans (mul_le_mul_of_nonneg_right (hd.trans (le_abs_self D))
      (abs_nonneg _))) (abs_nonneg _) (abs_nonneg _)

theorem prune_gradient (hv : v ∈ testFunctions O) (hw : w ∈ testFunctions Set.univ)
    (hc : ∀ y, |clip y| ≤ C) (hd : ∀ y, |deriv guardBump y| ≤ D)
    (x : Euc d) {t : ℝ} (ht : 0 < t) :
    gradSq (prune v w) x ≤ (1+t)*gradSq v x + ((1+t⁻¹)*(C*D)^2)*gradSq w x := by
  unfold gradSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [prune_pd hv hw, add_comm (clip _ * _), mul_assoc (1+t⁻¹), ← mul_pow]
  refine young_bound ht ?_ ?_
  · rw [abs_mul,abs_mul,abs_of_nonneg (guardBump.nonneg),abs_of_nonneg (bump.nonneg)]
    refine (mul_le_of_le_one_left (mul_nonneg bump.nonneg (abs_nonneg _)) guardBump.le_one).trans ?_
    exact mul_le_of_le_one_left (abs_nonneg _) (bump.le_one)
  · rw [abs_mul,abs_mul,abs_mul,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((hc _).trans (le_abs_self C))
      ((hd _).trans (le_abs_self D)) (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

end Moving
end Drum
end
