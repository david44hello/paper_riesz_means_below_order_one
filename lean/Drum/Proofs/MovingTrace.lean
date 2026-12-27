-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingObstacle
public import Mathlib.Analysis.PSeries

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! The summability required for the A6 trace argument follows from the
signed estimate at order zero. -/
variable {S U : Set (Euc d)} {t E σ : ℝ}

theorem not_empty (hU : IsFiniteVolOpen U) : U ≠ ∅ := by
  rintro rfl
  simpa using hU.2.1

theorem freq_energy (U : Set (Euc d)) (σ : ℝ) (hE : 0 < E) :
    freq U σ (Real.sqrt E) = deficit U σ E := by
  unfold freq deficit
  rw [Real.sq_sqrt hE.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hE.le]
  ring_nf

theorem count_upper (hs : SignedBound) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    (dirichletCount U E : ℝ) ≤
      (617 * vol U * weylConst 0 d) * E ^ ((d : ℝ)/2) := by
  have H := (hs hd hU (Real.sqrt_pos.mpr hE) (le_refl 0)).1
  rw [freq_energy U _ hE, deficit, riesz, ite_eq_left rfl, add_zero] at H
  have hL := loss_le_vol U (timeScale_pos hd (le_refl 0) (Real.sqrt_pos.mpr hE)).le
  have hw := weylConst_pos (le_refl 0) d
  rw [mul_assoc (617 * vol U)]
  apply (div_le_iff₀ (by positivity : 0 < weylConst 0 d * E ^ ((d:ℝ)/2))).mp
  linarith

theorem exp_bound {x C : ℝ} {n : ℕ} (hx : 0 ≤ x) (ht : 0 < t)
    (hn : (n:ℝ) + 1 ≤ C * x ^ ((d : ℝ)/2)) :
    Real.exp (-t * x) ≤ C ^ 2 * (d.factorial:ℝ) / t ^ d * (1 / ((n:ℝ) + 1) ^ 2) := by
  have hsq := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow, ← Real.rpow_mul_natCast hx] at hsq
  norm_num [show (d:ℝ) / 2 * 2 = d by ring] at hsq
  have h := Real.pow_div_factorial_le_exp (t*x) (by positivity) d
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [neg_mul, Real.exp_neg, ← one_div, div_mul_div_comm, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ t^d * (C^2 * x^d) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = C^2 * (t^d * x^d) := by ring
    _ ≤ C^2 * (Real.exp (t*x) * d.factorial) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem trace_summable (hs : SignedBound) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    Summable (fun j => Real.exp (-t * dirichletEig0 U j)) := by
  let C := 617 * vol U * weylConst 0 d
  have hp : Summable (fun j : ℕ => 1 / ((j:ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    ((hp.mul_left (C ^ 2 * (d.factorial:ℝ) / t ^ d)).mul_left (Real.exp t))
  intro j
  let x := dirichletEig0 U j + 1
  have hx : 0 < x := add_pos_of_nonneg_of_pos (dirichletEig0_nonneg _ _) one_pos
  have hn : j + 1 ≤ dirichletCount U x :=
    (le_dirichletCount_iff_eig_le hd hU (by omega)).mpr
      (show dirichletEig0 U j ≤ x by unfold x; linarith)
  have hc : (j:ℝ) + 1 ≤ C * x ^ ((d:ℝ)/2) :=
    le_trans (by exact_mod_cast hn) (count_upper hs hd hU hx)
  rw [show -t * dirichletEig0 U j = t + -t * x by unfold x; ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_bound hx.le ht hc) (Real.exp_pos t).le

theorem orderOne_summable (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) :
    Summable (fun j => max (1 - dirichletEig0 U j) 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 (dirichletEig0_tendsto_atTop hd hU) 1)
  refine summable_of_ne_finset_zero (s := Finset.range N) ?_
  intro j hj
  exact max_eq_right (sub_nonpos.mpr (hN _ (not_lt.mp (mt Finset.mem_range.mpr hj))))

theorem exp_difference {x y : ℝ} (ht : 0 < t) (hxy : x ≤ y) :
    t * Real.exp (-t) * (max (1-x) 0 - max (1-y) 0) ≤
      Real.exp (-t*x) - Real.exp (-t*y) := by
  by_cases hx : x ≤ 1
  · let z := min y 1
    have hz := le_min hxy hx
    have hz' : z ≤ 1 := min_le_right _ _
    have hzy : z ≤ y := min_le_left _ _
    have he : Real.exp (-t) ≤ Real.exp (-t*z) := Real.exp_le_exp.mpr (by nlinarith)
    have he' : Real.exp (-t*y) ≤ Real.exp (-t*z) := Real.exp_le_exp.mpr (by nlinarith)
    have hmax : max (1-x) 0 - max (1-y) 0 = z - x := by unfold z; grind
    rw [hmax]
    calc
      _ ≤ t * Real.exp (-t*z) * (z - x) := by
        gcongr
      _ ≤ Real.exp (-t*x) - Real.exp (-t*z) := by
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*(z-x)))
          (Real.exp_pos (-t*z)).le
        rw [← Real.exp_add, show t*(z-x) + -t*z = -t*x by ring] at h
        linarith
      _ ≤ _ := by linarith
  · have he : Real.exp (-t*y) ≤ Real.exp (-t*x) := Real.exp_le_exp.mpr (by nlinarith)
    rw [max_eq_right (by linarith : 1-x ≤ 0), max_eq_right (by linarith : 1-y ≤ 0)]
    linarith

def traceFactor (d : ℕ) (t : ℝ) := (4 * Real.pi * t) ^ ((d:ℝ)/2) * (t * Real.exp (-t))

theorem traceFactor_pos (d : ℕ) (ht : 0 < t) : 0 < traceFactor d t := by
  unfold traceFactor
  positivity

def gap (q : Heat) (S U : Set (Euc d)) (t : ℝ) :=
  (vol S - vol U) + q.value U t - q.value S t

theorem trace_gap (hs : SignedBound) (hd : 1 ≤ d) (ht : 0 < t) (hS : IsFiniteVolOpen S)
    (hU : IsFiniteVolOpen U) (hu : U ⊆ S) :
    traceFactor d t * (riesz S 1 1 - riesz U 1 1) ≤ gap .trace S U t := by
  have h := ((orderOne_summable hd hS).sub (orderOne_summable hd hU)).mul_left
    (t * Real.exp (-t))
  have h' := (trace_summable hs hd hS ht).sub (trace_summable hs hd hU ht)
  have H := h.tsum_le_tsum (fun j => exp_difference ht (dirichletEig0_anti_domain hd hU.1
    (Set.ne_empty_iff_nonempty.mp (not_empty hU)) hu j)) h'
  rw [tsum_mul_left, (orderOne_summable hd hS).tsum_sub (orderOne_summable hd hU),
      (trace_summable hs hd hS ht).tsum_sub (trace_summable hs hd hU ht)] at H
  simp only [traceFactor, gap, Heat.value, traceLoss, heatTrace, riesz, ite_eq_right one_ne_zero,
    rieszMean, ite_eq_right (not_empty hU), ite_eq_right (not_empty hS), Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left H
    (show 0 ≤ (4 * Real.pi * t) ^ ((d:ℝ)/2) by positivity)]

end Moving
end Drum
end
