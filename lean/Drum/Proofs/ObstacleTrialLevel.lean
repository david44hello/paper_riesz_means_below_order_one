-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialNash
public import Drum.Proofs.ObstacleTrialForm
public import Drum.Proofs.ObstacleTrialCombination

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

/-! Smooth truncation and the energy inequality for the excess. -/

variable {f g w : Euc d → ℝ} {a δ ε : ℝ} {v : ℕ → Euc d → ℝ}

def trunc (b : ContDiffBump (0 : ℝ)) (z : ℝ) := ∫ y in (0:ℝ)..z, b y

theorem trunc_deriv (b : ContDiffBump (0 : ℝ)) (x : ℝ) : HasDerivAt (trunc b) (b x) x :=
  intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
    (b.continuous.stronglyMeasurableAtFilter _ _) b.continuous.continuousAt

theorem trunc_smooth (b : ContDiffBump (0 : ℝ)) : ContDiff ℝ (∞ : WithTop ℕ∞) (trunc b) := by
  have h : ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) (trunc b) := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (trunc_deriv b x).differentiableAt, by simp, ?_⟩
    rw [show deriv (trunc b) = b from funext fun x => (trunc_deriv b x).deriv]
    exact b.contDiff
  simpa using h

theorem trunc_inner (b : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : |x| ≤ b.rIn) :
    trunc b x = x := by
  have he : trunc b x = ∫ _ in (0:ℝ)..x, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    rw [abs_le] at hx
    rcases Set.mem_uIcc.mp hy with h | h <;> constructor <;> linarith [h.1, h.2, b.rIn_pos]
  simp [he]

theorem trunc_outer (b : ContDiffBump (0 : ℝ)) (x : ℝ) : |trunc b x| ≤ b.rOut := by
  have hbasic (y : ℝ) : |trunc b y| ≤ |y| := by
    rw [trunc, ← Real.norm_eq_abs]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := y) (f := b) (C := 1)
      (fun t _ => by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one)
  have hp := b.rIn_pos.trans b.rIn_lt_rOut
  by_cases hx : |x| ≤ b.rOut
  · exact (hbasic x).trans hx
  have hy : ∃ y, |y| = b.rOut ∧ ∀ t ∈ Set.uIcc y x, b.rOut ≤ |t| := by
    rw [abs_le] at hx
    by_cases hn : x < -b.rOut
    · refine ⟨-b.rOut, by simp [hp.le], fun t ht => ?_⟩
      rw [Set.uIcc_of_ge hn.le] at ht
      linarith [ht.2, neg_le_abs t]
    have h : b.rOut ≤ x := le_of_not_ge fun h => hx ⟨not_lt.mp hn, h⟩
    refine ⟨b.rOut, abs_of_pos hp, fun t ht => ?_⟩
    rw [Set.uIcc_of_le h] at ht
    exact ht.1.trans (le_abs_self _)
  obtain ⟨y, he, hy⟩ := hy
  have hz : (∫ z in y..x, b z) = ∫ _ in y..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro z hz
    exact b.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hy z hz)
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (b.continuous.intervalIntegrable 0 y) (b.continuous.intervalIntegrable y x)
  rw [hz, intervalIntegral.integral_zero, add_zero] at hi
  rw [trunc, ← hi]
  exact (hbasic y).trans_eq he

theorem trunc_test (b : ContDiffBump (0 : ℝ)) (hf : f ∈ testFunctions S) :
    trunc b ∘ f ∈ testFunctions S := by
  have hz : trunc b 0 = 0 := by simp [trunc]
  refine ⟨(trunc_smooth b).comp hf.1, hf.2.1.comp_left hz, fun x hx => hf.2.2 ?_⟩
  by_contra hn
  refine (show x ∉ tsupport (trunc b ∘ f) from ?_) hx
  rw [notMem_tsupport_iff_eventuallyEq] at hn ⊢
  filter_upwards [hn] with y hy
  exact (congrArg (trunc b) hy).trans hz

theorem trunc_energy (b : ContDiffBump (0 : ℝ)) (hf : f ∈ testFunctions S) :
    energy (f - trunc b ∘ f) + energy (trunc b ∘ f) ≤ energy f := by
  have hg := trunc_test b hf
  have hi := grad_int ((testFunctions S).sub_mem hf hg)
  have hj := grad_int hg
  unfold energy
  rw [← integral_add hi hj]
  refine integral_mono (hi.add hj) (grad_int hf) fun x => ?_
  unfold gradSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := ((hf.1.differentiable (by simp)) x).hasFDerivAt
  have hc := (trunc_deriv b (f x)).comp_hasFDerivAt x h
  have hu : pd i (trunc b ∘ f) x = b (f x) * pd i f x := by
    unfold pd
    rw [hc.fderiv]
    rfl
  have hw : pd i (f - trunc b ∘ f) x = pd i f x - b (f x) * pd i f x := by
    unfold pd
    rw [(h.sub hc).fderiv]
    rfl
  rw [hu, hw]
  nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ b (f x) from b.nonneg)
    (sub_nonneg.mpr (show b (f x) ≤ 1 from b.le_one))) (sq_nonneg (pd i f x))]

def shiftedCoeff (S : Set (Euc d)) (t : ℝ) (c : ℕ → ℝ) (i : ℕ) :=
  dirichletEig0 S i / t * c i

theorem rem_shift (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ)
    (hf : f ∈ testFunctions S) (hg : g ∈ testFunctions S) (ht : 0 < t) :
    remEnergy S v I c f - remEnergy S v I c g = energy f - energy g -
      2 * t * l2Inner (mix v I (shiftedCoeff S t c)) (f - g) := by
  rw [hv.mix_ip _ _ ((memTest hf).sub (memTest hg)), remEnergy, remEnergy,
    add_sub_add_comm, ← Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_add_neg
      (energy f - energy g), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_eq (hv.lp i) ((memTest hf).sub (memTest hg)),
    MemLp.toLp_sub (memTest hf) (memTest hg), inner_sub_right, inner_eq, inner_eq, shiftedCoeff]
  field_simp
  ring

theorem excess_test (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ) (ht : 0 < t)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hf : f ∈ testFunctions S)
    (he : err S v I c f ≤ ε) :
    ∃ w ∈ testFunctions S, (∀ x, w x ≠ 0 → δ ≤ excess a f x) ∧
      mass (excess (a + 2 * δ) f) ≤ mass w ∧
      energy w ≤ ε + 2 * t * l2Inner (mix v I (shiftedCoeff S t c)) w := by
  let b : ContDiffBump (0 : ℝ) := ⟨a + δ, a + 2 * δ, by positivity, by linarith⟩
  have hg := trunc_test b hf
  have hw := (testFunctions S).sub_mem hf hg
  refine ⟨_, hw, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : |f x| ≤ a + δ
    · exact False.elim (hx (sub_eq_zero.mpr (trunc_inner b h).symm))
    exact le_trans (by linarith : δ ≤ |f x| - a) (le_max_left _ _)
  · refine integral_mono (sqInt (excess_lp (by positivity) (memTest hf))) (sqInt (memTest hw))
      fun x => sq_le_sq.mpr ?_
    rw [abs_of_nonneg (excess_nonneg _ _ _)]
    have hh : |trunc b (f x)| ≤ a + 2 * δ := trunc_outer b _
    exact max_le (by
      change |f x| - (a + 2 * δ) ≤ |f x - trunc b (f x)|
      linarith [abs_sub_abs_le_abs_sub (f x) (trunc b (f x))]) (abs_nonneg _)
  · unfold err at he
    linarith only [trunc_energy b hf, hv.rem_nonneg I c hg, rem_shift hv I c hf hg ht,
      he, mass_nn (f - mix v I c)]

end ObstacleTrial
end Drum
end
