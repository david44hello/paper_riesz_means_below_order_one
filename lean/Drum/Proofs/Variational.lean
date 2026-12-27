-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Spectrum
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ} {U : Set (Euc d)} {s t : ℝ}

theorem weylConst_pos {σ : ℝ} (hσ : 0 ≤ σ) (d : ℕ) : 0 < weylConst σ d := by
  unfold weylConst
  positivity

theorem timeScale_pos {σ k : ℝ} (hd : 1 ≤ d) (hσ : 0 ≤ σ) (hk : 0 < k) :
    0 < timeScale d σ k := by
  have : 0 < d := hd
  unfold timeScale
  positivity

theorem energy_nonneg (v : Euc d → ℝ) : 0 ≤ energy v :=
  integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem cost_nonneg (U : Set (Euc d)) (hs : 0 ≤ s) (v : Euc d → ℝ) : 0 ≤ cost U s v :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hs (energy_nonneg v))

theorem loss_le_cost (hs : 0 ≤ s) {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    loss U s ≤ cost U s v := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hv)
  rintro _ ⟨w, _, rfl⟩
  exact cost_nonneg U hs w

theorem le_loss {c : ℝ} (h : ∀ v ∈ testFunctions U, c ≤ cost U s v) : c ≤ loss U s := by
  refine le_csInf ⟨_, 0, (testFunctions U).zero_mem, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

theorem loss_nonneg (U : Set (Euc d)) (hs : 0 ≤ s) : 0 ≤ loss U s :=
  le_loss fun v _ => cost_nonneg U hs v

theorem loss_le_vol (U : Set (Euc d)) (hs : 0 ≤ s) : loss U s ≤ vol U := by
  apply (loss_le_cost hs (testFunctions U).zero_mem).trans
  simp [cost, energy, gradSq, pd, vol, Measure.real]

theorem loss_mono (U : Set (Euc d)) (hs : 0 ≤ s) (hst : s ≤ t) : loss U s ≤ loss U t := by
  refine le_loss fun v hv => (loss_le_cost hs hv).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (energy_nonneg v))

theorem loss_ratio (U : Set (Euc d)) (hs : 0 < s) (hst : s ≤ t) :
    loss U t ≤ (t / s) * loss U s := by
  have ht := hs.trans_le hst
  rw [mul_comm, ← div_le_iff₀ (div_pos ht hs)]
  refine le_loss fun v hv => (div_le_iff₀ (div_pos ht hs)).mpr ?_
  refine (loss_le_cost ht.le hv).trans ?_
  have hx : 0 ≤ ∫ x in U, (1 - v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold cost
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hst hx]

theorem loss_concave (U : Set (Euc d)) : ConcaveOn ℝ (Set.Ici 0) (loss U) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine le_loss fun v hv => ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (loss_le_cost hx hv) ha)
    (mul_le_mul_of_nonneg_left (loss_le_cost hy hv) hb)).trans ?_
  unfold cost
  apply le_of_eq
  linear_combination (∫ z in U, (1 - v z) ^ 2) * hab

theorem loss_continuous (U : Set (Euc d)) (hs : 0 < s) : ContinuousAt (loss U) s := by
  have hi : s ∈ interior (Set.Ici (0 : ℝ)) := by simpa using hs
  exact (loss_concave U).continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hi)

/-- The Poincaré inequality on the Dirichlet form core, with no chosen constant. -/
def HasPoincare (U : Set (Euc d)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v ∈ testFunctions U, c * mass v ≤ energy v

theorem half_volume (hU : IsFiniteVolOpen U) {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    vol U / 2 ≤ (∫ x in U, (1 - v x) ^ 2) + mass v := by
  have hv2 : Integrable (fun x => v x ^ 2) :=
    (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
  have hv1 : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have hc : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  have hi : IntegrableOn (fun x => (1 - v x) ^ 2) U := by
    simp_rw [sub_sq, one_pow, mul_one]
    exact (hc.sub (hv1.integrableOn.const_mul _)).add hv2.integrableOn
  have hconst : vol U / 2 = ∫ _ in U, (1 / 2 : ℝ) := by
    simp [vol, Measure.real, div_eq_mul_inv]
  rw [hconst]
  calc
    _ ≤ ∫ x in U, ((1 - v x) ^ 2 + v x ^ 2) := by
        refine integral_mono (integrableOn_const hU.2.2.ne) (hi.add hv2.integrableOn) ?_
        intro x
        dsimp
        nlinarith [sq_nonneg (v x - 1 / 2)]
    _ ≤ _ := by
        rw [integral_add hi hv2.integrableOn]
        exact add_le_add le_rfl (setIntegral_le_integral hv2 (Filter.Eventually.of_forall fun x =>
          sq_nonneg _) )

theorem loss_pos_of_poincare (hU : IsFiniteVolOpen U) (hp : HasPoincare U) (hs : 0 < s) :
    0 < loss U s := by
  obtain ⟨c, hc, h⟩ := hp
  have hV := hU.vol_pos
  let m := min 1 (s * c)
  have hm : 0 < m := lt_min zero_lt_one (mul_pos hs hc)
  refine lt_of_lt_of_le (mul_pos hm (half_pos hV)) (le_loss fun v hv => ?_)
  refine (mul_le_mul_of_nonneg_left (half_volume hU hv) hm.le).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (min_le_left _ _)
  · refine (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (s*c))
      (show 0 ≤ mass v from integral_nonneg fun _ => sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h v hv) hs.le

/-- Unit balls are genuine positive finite-volume examples in every positive dimension. -/
theorem unitBall_example (d : ℕ) :
    IsFiniteVolOpen (Metric.ball (0 : Euc d) 1) := by
  exact ⟨Metric.isOpen_ball, Metric.isOpen_ball.measure_pos volume
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, Metric.isBounded_ball.measure_lt_top⟩

end Drum
end
