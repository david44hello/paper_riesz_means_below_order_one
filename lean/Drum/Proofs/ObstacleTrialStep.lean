-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialLevel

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

variable {v : ℕ → Euc d → ℝ} {f g w : Euc d → ℝ} {a δ T D P r : ℝ}

theorem level_pair (hf : MemLp f 2) (hg : MemLp g 2) (hw : MemLp w 2)
    (ha : 0 ≤ a) (hp : 0 ≤ P) (hap : a ≤ 4 * P * δ)
    (hs : ∀ x, w x ≠ 0 → δ ≤ excess a f x) :
    2 * l2Inner g w ≤ mass w + (2 * mass (excess a g) +
      (2 * (4 * P) ^ 2) * mass (excess a f)) := by
  have hw' := sqInt hw
  have hg' := (sqInt (excess_lp ha hg)).const_mul (2:ℝ)
  have hf' := (sqInt (excess_lp ha hf)).const_mul (2 * (4 * P) ^ 2)
  have hi : Integrable (fun x => 2 * excess a g x ^ 2 + (2 * (4 * P) ^ 2) * excess a f x ^ 2) :=
    hg'.add hf'
  unfold l2Inner mass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hg' hf', ← integral_add hw' hi]
  refine integral_mono ((hg.integrable_mul hw).const_mul 2) (hw'.add hi) fun x => ?_
  change 2 * (g x * w x) ≤ w x ^ 2 + (2 * excess a g x ^ 2 + 2 * (4 * P) ^ 2 * excess a f x ^ 2)
  by_cases hx : w x = 0
  · rw [hx, mul_zero, mul_zero]
    positivity
  have h₁ : |g x| - a ≤ excess a g x := le_max_left _ _
  have h₂ := hap.trans (mul_le_mul_of_nonneg_left (hs x hx) (by positivity))
  have h₃ : |g x| ≤ excess a g x + 4 * P * excess a f x := by linarith
  nlinarith only [sq_nonneg (g x - w x), pow_le_pow_left₀ (abs_nonneg _) h₃ 2,
    sq_abs (g x), sq_nonneg (excess a g x - 4 * P * excess a f x)]

private theorem step_arith {M E L : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hT : 0 < T) (hD : 1 ≤ D) (hP : 1 ≤ P)
    (hl : 4096 * D * P ^ 2 * t ≤ r ^ 2) (hm : 0 ≤ M)
    (he : E ≤ t * T / (4 * D) + 2 * t * L)
    (hs : r ^ 2 * M ≤ 2 * E)
    (hg : 2 * L ≤ M + (2 * T + (2 * (4 * P) ^ 2) * (4 * T))) :
    2 * M + 2 * (t * T / (4 * D)) ≤ T / D := by
  have hd : 0 < D := by linarith
  have hp : 1 ≤ P ^ 2 := by nlinarith
  have hdp : 1 ≤ D * P ^ 2 := one_le_mul_of_one_le_of_one_le hD hp
  have hε : t * T / (4 * D) ≤ t * T := div_le_self (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hl hm
  have hmul' := mul_le_mul_of_nonneg_right hdp (mul_nonneg ht.le hm)
  have hmul'' := mul_le_mul_of_nonneg_right hp (mul_pos ht hT).le
  have h₁ : 4 * D * M ≤ T := by
    apply le_of_mul_le_mul_left _ (show 0 < 512 * P ^ 2 * t by positivity)
    linarith only [hε, hmul, hmul', hmul'', he, hs, mul_le_mul_of_nonneg_left hg ht.le,
      show 0 ≤ D * P ^ 2 * t * M by positivity, mul_pos ht hT]
  field_simp
  nlinarith only [h₁, mul_le_mul_of_nonneg_right ht' hT.le]

/-- Uniform contraction of the excess for all normalized vectors in
the spectral subspace in one step of the iteration. -/
theorem level_step (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (hδ : 0 < δ) (hr : 0 < r)
    (hT : 0 < T) (hD : 1 ≤ D) (hP : 1 ≤ P) (hap : a ≤ 4 * P * δ)
    (hl : 4096 * D * P ^ 2 * t ≤ r ^ 2) (hs : 8 * (r ^ d * unitVol d) * T ≤ δ ^ 2)
    (h₁ : mass (excess a (mix v I c)) ≤ T)
    (h₂ : mass (excess a (mix v I (shiftedCoeff S t c))) ≤ T) :
    mass (excess (a + 2 * δ) (mix v I c)) ≤ T / D := by
  have hd : 0 < D := by linarith
  let ε := t * T / (4 * D)
  have hε : ε ≤ T := by
    unfold ε
    exact (div_le_self (by positivity) (by linarith)).trans (mul_le_of_le_one_left hT.le ht')
  obtain ⟨f, hf, he⟩ := hv.approx I c ε (by unfold ε; positivity)
  obtain ⟨w, hw, hw', hmw, hew⟩ := excess_test hv I c ht ha hδ hf he
  have hF := hv.mix_lp I c
  have hG := hv.mix_lp I (shiftedCoeff S t c)
  have hm : mass (f - mix v I c) ≤ ε :=
    (le_add_of_nonneg_right (hv.rem_nonneg I c hf)).trans he
  have hb := excess_perturb ha (memTest hf) hF
  have hmf : mass (excess a f) ≤ 4 * T := by linarith only [hb, hm, hε, h₁]
  have hsup := small_support hw (memTest hf) ha hδ hr hw' (by
    have h := mul_le_mul_of_nonneg_left hmf
      (show 0 ≤ 2 * (r ^ d * unitVol d) from mul_nonneg zero_le_two
        (mul_nonneg (pow_nonneg hr.le d) (unitVol_nonneg d)))
    linarith only [h, hs])
  have hip := level_pair (memTest hf) hG (memTest hw) ha (zero_le_one.trans hP) hap hw'
  have hc := step_arith ht ht' hT hD hP hl (mass_nn w) hew hsup
    (hip.trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      (mul_le_mul_of_nonneg_left hmf (by positivity)))))
  have hh : mass (mix v I c - f) = mass (f - mix v I c) := by
    simp only [mass, Pi.sub_apply, sub_sq_comm (mix v I c _) (f _)]
  have hz := excess_perturb (show 0 ≤ a + 2 * δ by positivity) hF (memTest hf)
  rw [hh] at hz
  unfold ε at hm
  linarith only [hz, hmw, hm, hc]

end ObstacleTrial
end Drum
end
