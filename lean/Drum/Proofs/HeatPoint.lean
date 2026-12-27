-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.HeatFacts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier

private theorem heat_integrable {d : ℕ} {S : Set (Euc d)} {f : Euc d → ℝ}
    (hS : IsFiniteVolOpen S) (hf : OnSet S f) : Integrable f := by
  have hχ : MemLp (S.indicator fun _ => (1 : ℝ)) 2 :=
    memLp_indicator_const 2 hS.1.measurableSet.nullMeasurableSet 1 (Or.inr hS.2.2.ne)
  refine (hf.1.integrable_mul hχ).congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ S
  · simp [hy]
  · simp [hy, hf.2 y hy]

/-- Fubini for a fixed row. The kernel at the second time is bounded, and
both the row at the first time and the input are in L¹ by finite volume. -/
theorem applyHeat_add {d : ℕ} {S : Set (Euc d)} {K : Family d} {f : Euc d → ℝ}
    (hS : IsFiniteVolOpen S) (hk : KernelFacts S K) (hf : OnSet S f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Euc d) :
    applyHeat K (s + t) f x = applyHeat K s (applyHeat K t f) x := by
  have hrow := heat_integrable hS (hk.rows s hs x).1
  have hp := hrow.mul_prod (heat_integrable hS hf)
  obtain ⟨B, _, hB⟩ := hk.bound t ht
  let F := fun y z => (K s x y * f z) * K t y z
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hp.norm.mul_const B).mono'
      (hp.aestronglyMeasurable.mul (hk.meas t ht).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ⟨y,z⟩ => ?_
    change ‖(K s x y * f z) * K t y z‖ ≤ ‖K s x y * f z‖ * B
    rw [norm_mul, Real.norm_eq_abs (K t y z), abs_of_nonneg (hk.nonneg t ht y z)]
    exact mul_le_mul_of_nonneg_left (hB y z) (norm_nonneg _)
  unfold applyHeat l2Inner
  refine Eq.trans ?_ ((integral_integral_swap (f := F) hF).symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [hk.compose s t hs ht x z, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp [F]
    ring
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp [F]
    ring

/-- Apply the a.e. identity at time t-s inside the integral at time s.
Sending s down to zero recovers the value of the interior representative. -/
theorem point_action {d : ℕ} {S : Set (Euc d)} {K : Family d} {v : ℕ → Euc d → ℝ}
    (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hk : KernelFacts S K)
    (h0 : InitialValues S K) (ha : BasisAction S K v) (hv : ∀ i, OnSet S (v i))
    (hc : ∀ i, ContDiffOn ℝ ∞ (v i) S) :
    ∀ t : ℝ, 0 < t → ∀ i x,
      applyHeat K t (v i) x = Real.exp (-t * dirichletEig0 S i) * v i x := by
  -- The barrier interface fixes the dimension range. The argument works in any dimension.
  intro t ht i x
  by_cases hx : x ∈ S
  · have hcont : ContinuousAt (v i) x :=
      (hc i).continuousOn.continuousAt (hS.1.mem_nhds hx)
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he : Tendsto (fun s : ℝ => Real.exp (-(t - s) * dirichletEig0 S i))
        (𝓝[>] 0) (𝓝 (Real.exp (-t * dirichletEig0 S i))) := by
      have hu := (hid.const_sub t).neg.mul_const (dirichletEig0 S i)
      rw [sub_zero] at hu
      exact Real.continuous_exp.continuousAt.tendsto.comp hu
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (he.mul (h0 (v i) (hv i) x hx hcont)) ?_
    filter_upwards [self_mem_nhdsWithin, hid.eventually (gt_mem_nhds ht)] with s hs hst
    have hu : 0 < t - s := sub_pos.mpr hst
    have h := applyHeat_add hS hk (hv i) (show 0 < s from hs) hu x
    rw [add_sub_cancel] at h
    refine h.trans ?_
    unfold applyHeat l2Inner
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ha (t-s) hu i] with y hy
    change applyHeat K (t-s) (v i) y * K s x y = _
    rw [hy, mul_assoc]
  · have hz : K t x = fun _ => 0 := by
      funext y
      rw [hk.symm t ht x y, (hk.rows t ht y).1.2 x hx]
    simp [applyHeat, l2Inner, hz, (hv i).2 x hx]

/-- Compare the action with the mass of a ball times the value at its
center. Inside the ball use the oscillation of f. Outside, only the L¹ norm
of f enters, multiplied by the off-diagonal kernel bound. -/
private theorem heat_local_error {d : ℕ} {S : Set (Euc d)} {K : Family d}
    {f : Euc d → ℝ} (hS : IsFiniteVolOpen S) (hk : KernelFacts S K)
    (hf : OnSet S f) {x : Euc d} {t r δ B : ℝ} (ht : 0 < t)
    (hnear : ∀ y ∈ Metric.ball x r, dist (f y) (f x) ≤ δ)
    (hfar : ∀ y, r ≤ ‖x - y‖ → K t x y ≤ B) :
    dist (applyHeat K t f x) (f x * ∫ y in Metric.ball x r, K t x y) ≤
      δ * (∫ y in Metric.ball x r, K t x y) + |B| * ∫ y, ‖f y‖ := by
  have hm : MeasurableSet (Metric.ball x r) := measurableSet_ball
  have hrow := (hk.rows t ht x).1
  have hg := (heat_integrable hS hrow).indicator hm
  have hi := heat_integrable hS hf
  have hprod : Integrable (fun y => f y * K t x y) := hf.1.integrable_mul hrow.1
  unfold applyHeat l2Inner
  rw [dist_eq_norm, ← integral_indicator hm, ← integral_const_mul,
    ← integral_sub hprod (hg.const_mul (f x)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul δ) (hi.norm.const_mul |B|)]
  refine norm_integral_le_of_norm_le ((hg.const_mul δ).add (hi.norm.const_mul |B|))
    (ae_of_all _ fun y => ?_)
  change ‖f y * K t x y - f x * (Metric.ball x r).indicator (K t x) y‖ ≤
    δ * (Metric.ball x r).indicator (K t x) y + |B| * ‖f y‖
  by_cases hy : y ∈ Metric.ball x r
  · rw [indicator_of_mem hy, ← sub_mul, norm_mul, Real.norm_of_nonneg (hk.nonneg t ht x y),
      ← dist_eq_norm]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hnear y hy) (hk.nonneg t ht x y))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  · have hr : r ≤ ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact le_of_not_gt (fun h => hy (Metric.mem_ball.mpr h))
    rw [indicator_of_notMem hy, mul_zero, sub_zero, mul_zero, zero_add,
      norm_mul, Real.norm_of_nonneg (hk.nonneg t ht x y), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hfar y hr).trans (le_abs_self B)) (norm_nonneg _)

/-- Ball mass converging to one and uniform decay away from the diagonal
give convergence at every interior continuity point of an L² input. -/
theorem initialValues_of_bounds {d : ℕ} {S : Set (Euc d)} {K : Family d}
    (hS : IsFiniteVolOpen S) (hk : KernelFacts S K)
    (hmass : ∀ x ∈ S, ∀ r : ℝ, 0 < r →
      Tendsto (fun t => ∫ y in Metric.ball x r, K t x y) (𝓝[>] 0) (𝓝 1))
    (htail : ∀ r : ℝ, 0 < r → ∃ M : ℝ → ℝ,
      Tendsto M (𝓝[>] 0) (𝓝 0) ∧
      ∀ t : ℝ, 0 < t → ∀ x y, r ≤ ‖x - y‖ → K t x y ≤ M t) :
    InitialValues S K := by
  intro f hf x hx hc
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.preimage_mem_nhds (Metric.ball_mem_nhds (f x) (half_pos hε)))
  have hnear : ∀ y ∈ Metric.ball x r, dist (f y) (f x) ≤ ε / 2 :=
    fun _ hy => (Metric.mem_ball.mp (hsub hy)).le
  obtain ⟨M, hM, hfar⟩ := htail r hr
  let A := fun t => ∫ y in Metric.ball x r, K t x y
  have hA : Tendsto A (𝓝[>] 0) (𝓝 1) := hmass x hx r hr
  have hlim : Tendsto (fun t => ε / 2 * A t + |M t| * (∫ y, ‖f y‖) +
      dist (f x * A t) (f x)) (𝓝[>] 0) (𝓝 (ε / 2)) := by
    simpa only [mul_one, abs_zero, zero_mul, add_zero, dist_self] using
      ((hA.const_mul (ε / 2)).add (hM.abs.mul_const (∫ y, ‖f y‖))).add
        ((hA.const_mul (f x)).dist (tendsto_const_nhds (x := f x)))
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (half_lt_self hε))]
    with t ht hlt
  refine (dist_triangle _ (f x * A t) _).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add_left
    (heat_local_error hS hk hf ht hnear (hfar t ht x)) _) hlt


end Barrier

end Drum
end
