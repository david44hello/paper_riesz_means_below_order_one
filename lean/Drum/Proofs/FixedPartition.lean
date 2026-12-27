-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedDual

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### A common partition for finitely many tests

A finite family of scalar or vector tests is approximated uniformly by
sampling it at the same points and using the same nonnegative weights. -/

structure Weights (s : Finset (Euc d)) (p : Euc d → Euc d → ℝ) : Prop where
  test : ∀ i ∈ s, Test (p i)
  nonneg : ∀ i ∈ s, ∀ x, 0 ≤ p i x
  total : ∀ x, ∑ i ∈ s, p i x ≤ 1

private theorem weights_of_bumps (b : ∀ i : Euc d, ContDiffBump i) (s : Finset (Euc d)) :
    ∃ p, Weights s p ∧
      (∀ x, (∃ i ∈ s, b i x = 1) → ∑ i ∈ s, p i x = 1) ∧
      ∀ i ∈ s, ∀ x, b i x = 0 → p i x = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp
  | @insert i s hi ih =>
    obtain ⟨p, hp, h1, h0⟩ := ih
    let q (j x : Euc d) : ℝ := if j = i then b i x else (1 - b i x) * p j x
    have hqi : q i = (b i : Euc d → ℝ) := by funext; simp [q]
    have hqj (j) (hj : j ∈ s) : q j = fun x => (1 - b i x) * p j x := by
      have hn : j ≠ i := by rintro rfl; contradiction
      simp only [q, ite_eq_right hn]
    have he (x) : ∑ j ∈ insert i s, q j x = b i x + (1 - b i x) * ∑ j ∈ s, p j x := by
      rw [Finset.sum_insert hi, hqi, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [hqj j hj]
    have hc : Test (b i : Euc d → ℝ) := ⟨(b i).contDiff (n := 1), (b i).hasCompactSupport⟩
    refine ⟨q, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hqi]
      rw [hqj j hj]
      exact ⟨(contDiff_const.sub hc.1).mul (hp.test j hj).1,
        (hp.test j hj).2.mul_left (f := fun x => 1 - b i x)⟩
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hqi]
        exact (b _).nonneg
      rw [hqj j hj]
      exact mul_nonneg (sub_nonneg.mpr (b i).le_one) (hp.nonneg j hj x)
    · intro x
      rw [he]
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr ((b i).le_one (x := x))) (hp.total x)]
    · rintro x ⟨j, hj, hjx⟩
      rw [he]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hjx]
      rw [h1 x ⟨j, hj, hjx⟩]
      ring
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hqi]
      simp [hqj j hj, h0 j hj x hx]

theorem weights_cover {K : Set (Euc d)} (hK : IsCompact K) (O : Euc d → Set (Euc d))
    (ho : ∀ x ∈ K, O x ∈ 𝓝 x) :
    ∃ s : Finset (Euc d), ∃ p, Weights s p ∧
      (∀ x ∈ K, ∑ i ∈ s, p i x = 1) ∧ ∀ i ∈ s, ∀ x, p i x ≠ 0 → x ∈ O i := by
  have hr (x : Euc d) : ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.ball x r ⊆ O x) := by
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (ho x hx)
      exact ⟨r, hr, fun _ => h⟩
    exact ⟨1, one_pos, fun h => (hx h).elim⟩
  choose r hr hrO using hr
  let b : ∀ i : Euc d, ContDiffBump i := fun i =>
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  obtain ⟨a, ha, hf, hc⟩ := hK.elim_finite_subcover_image
    (b := K) (c := fun i => Metric.ball i (r i / 2))
    (fun _ _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hr x))⟩)
  obtain ⟨p, hp, h1, h0⟩ := weights_of_bumps b hf.toFinset
  refine ⟨_, p, hp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hc hx)
    exact h1 x ⟨i, hf.mem_toFinset.mpr hi, (b i).one_of_mem_closedBall
      (Metric.ball_subset_closedBall hix)⟩
  · intro i hi x hx
    apply hrO i (ha (hf.mem_toFinset.mp hi))
    by_contra hn
    exact hx (h0 i hi x ((b i).zero_of_le_dist (le_of_not_gt hn)))

theorem cutoff {K : Set (Euc d)} (hK : IsCompact K) (hU : IsOpen U) (hku : K ⊆ U) :
    ∃ f : Euc d → ℝ, Test f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ K, f x = 1) ∧ ∀ x ∉ U, f x = 0 := by
  obtain ⟨s, p, hp, h1, h0⟩ := weights_cover hK (fun _ => U)
    (fun _ hx => hU.mem_nhds (hku hx))
  exact ⟨_, Test.sum s hp.test, fun x => ⟨Finset.sum_nonneg (fun i hi => hp.nonneg i hi x),
    hp.total x⟩, h1, fun x hx => Finset.sum_eq_zero fun i hi => by
      by_contra hn
      exact hx (h0 i hi x hn)⟩

theorem approximate_family {ι : Type*} [Finite ι] {f : ι → Euc d → ℝ}
    (hf : ∀ i, Test (f i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset (Euc d), ∃ p, Weights s p ∧ ∀ i x,
      |f i x - ∑ j ∈ s, f i j * p j x| ≤ δ := by
  let K := ⋃ i, tsupport (f i)
  have hK : IsCompact K := isCompact_iUnion fun i => (hf i).2
  let O (j : Euc d) := {x | ∀ i, |f i x - f i j| < δ}
  have ho (j) (_ : j ∈ K) : O j ∈ 𝓝 j := by
    change ∀ᶠ x in 𝓝 j, ∀ i, |f i x - f i j| < δ
    rw [Filter.eventually_all]
    intro i
    simpa only [Real.dist_eq] using
      ((hf i).1.continuous.tendsto j).eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨s, p, hp, h1, h0⟩ := weights_cover hK O ho
  refine ⟨s, p, hp, fun i x => ?_⟩
  have hx : f i x * ∑ j ∈ s, p j x = f i x := by
    by_cases hm : x ∈ K
    · rw [h1 x hm, mul_one]
    have hz : f i x = 0 := by
      by_contra hn
      exact hm (mem_iUnion.mpr ⟨i, subset_tsupport (f i) (Function.mem_support.mpr hn)⟩)
    rw [hz, zero_mul]
  calc
    _ = |∑ j ∈ s, (f i x - f i j) * p j x| := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx]
    _ ≤ ∑ j ∈ s, |(f i x - f i j) * p j x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, δ * p j x := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hn : p j x = 0
      · simp [hn]
      rw [abs_mul, abs_of_nonneg (hp.nonneg j hj x)]
      exact mul_le_mul_of_nonneg_right ((h0 j hj x hn) i).le (hp.nonneg j hj x)
    _ ≤ δ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hδ.le (hp.total x)

end Fixed
end Drum
end
