-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialSpectral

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

variable {v y : ℕ → Euc d → ℝ} {f g b w : Euc d → ℝ}

/-- A bounded continuous real multiplier. -/
structure Mult (b : Euc d → ℝ) : Prop where
  cont : Continuous b
  bdd : ∃ C : ℝ, ∀ x, |b x| ≤ C

theorem Mult.of_compact (hc : Continuous b) (hb : HasCompactSupport b) : Mult b := by
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport b) from hb).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨hc, max C 0, fun x => ?_⟩
  by_cases hx : b x = 0
  · rw [hx, abs_zero]
    exact le_max_right _ _
  rw [← Real.norm_eq_abs]
  exact (hC x (subset_tsupport _ (Function.mem_support.mpr hx))).trans (le_max_left _ _)

theorem Mult.lp (hb : Mult b) (hf : MemLp f 2) : MemLp (b * f) 2 := by
  obtain ⟨C, hC⟩ := hb.bdd
  refine (hf.const_mul C).of_le (hb.cont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  change ‖b x * f x‖ ≤ ‖C * f x‖
  rw [norm_mul, norm_mul, Real.norm_eq_abs (b x), Real.norm_eq_abs C]
  exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self _)) (norm_nonneg _)

def quad (b f : Euc d → ℝ) := ∫ x, b x * f x ^ 2

theorem Mult.int (hb : Mult b) (hf : MemLp f 2) : Integrable (fun x => b x * f x ^ 2) := by
  simp only [sq, ← mul_assoc]
  exact (hb.lp hf).integrable_mul hf

theorem quad_inner (b f : Euc d → ℝ) : quad b f = l2Inner (b * f) f := by
  simp only [quad, l2Inner, Pi.mul_apply, mul_assoc, sq]

/-- L² convergence of chosen representatives. -/
structure Converges (F : ℕ → Euc d → ℝ) (f : Euc d → ℝ) : Prop where
  lp : ∀ n, MemLp (F n) 2
  lim : MemLp f 2
  dist : Tendsto (fun n => mass (F n - f)) atTop (𝓝 0)

variable {F : ℕ → Euc d → ℝ}

theorem Converges.mul (h : Converges F f) (hb : Mult b) :
    Converges (fun n => b * F n) (b * f) := by
  refine ⟨fun n => hb.lp (h.lp n), hb.lp h.lim, ?_⟩
  obtain ⟨C, hC⟩ := hb.bdd
  have ht := h.dist.const_mul (C ^ 2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun x => sq_nonneg _) ?_
  intro n
  dsimp only
  rw [← mul_sub, mass, mass, ← integral_const_mul]
  have hn := (h.lp n).sub h.lim
  refine integral_mono (sqInt (hb.lp hn)) ((sqInt hn).const_mul _) ?_
  intro x
  dsimp only
  rw [Pi.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hC x).trans (le_abs_self _))) (sq_nonneg _)

theorem Converges.toLp (h : Converges F f) :
    Tendsto (fun n => (h.lp n).toLp (F n)) atTop (𝓝 (h.lim.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := h.dist.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [← norm_sq_eq ((h.lp n).sub h.lim), Real.sqrt_sq (norm_nonneg _),
    MemLp.toLp_sub]

theorem Converges.ip {G : ℕ → Euc d → ℝ} (h : Converges F f) (k : Converges G g) :
    Tendsto (fun n => l2Inner (F n) (G n)) atTop (𝓝 (l2Inner f g)) := by
  simpa only [inner_eq] using (h.toLp.inner (𝕜 := ℝ) k.toLp)

theorem Converges.fixed (hf : MemLp f 2) : Converges (fun _ => f) f :=
  ⟨fun _ => hf, hf, by simp [mass]⟩

theorem Converges.norm (h : Converges F f) :
    Tendsto (fun n => mass (F n)) atTop (𝓝 (mass f)) := by
  simpa only [mass, sq, l2Inner] using h.ip h

theorem Converges.weight (h : Converges F f) (hb : Mult b) :
    Tendsto (fun n => quad b (F n)) atTop (𝓝 (quad b f)) := by
  simp only [quad_inner]
  exact (h.mul hb).ip h

theorem Trace.tendsto (h : Trace U t y) (hF : Converges F f) :
    Tendsto (fun n => positive U t y (F n)) atTop (𝓝 (positive U t y f)) := by
  unfold positive
  refine tendsto_finsetSum _ fun i hi => ?_
  exact (((Converges.fixed (h.norm i hi).1).ip hF).pow 2).const_mul _

end ObstacleTrial
end Drum
end
