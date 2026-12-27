-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

private theorem ht33pow_comparison : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ n : ℕ, a ^ n ≤ b ^ n := by
  intro a b ha hab n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)
private theorem term_le_exp : ∀ (x : ℝ) {n : ℕ}, 1 ≤ n → (max (1 + x / (n : ℝ)) 0) ^ n ≤ Real.exp x := by
  intro x n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase : max (1 + x / (n : ℝ)) 0 ≤ Real.exp (x / (n : ℝ)) := by
    refine max_le ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (x / (n : ℝ))]
  calc (max (1 + x / (n : ℝ)) 0) ^ n
      ≤ (Real.exp (x / (n : ℝ))) ^ n := ht33pow_comparison (le_max_right _ _) hbase n
    _ = Real.exp ((n : ℝ) * (x / (n : ℝ))) := by rw [Real.exp_nat_mul]
    _ = Real.exp x := by
        rw [← mul_div_assoc, mul_comm (n : ℝ) x, mul_div_assoc, div_self hn0, mul_one]
private theorem exp_le_one_plus_div_pow : ∀ (x : ℝ) {n : ℕ},
    0 < (n : ℝ) → 0 < (n : ℝ) + x →
    Real.exp ((n : ℝ) * (x / ((n : ℝ) + x))) ≤ (1 + x / (n : ℝ)) ^ n := by
  intro x n hn hnx
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn
  have hnx0 : (n : ℝ) + x ≠ 0 := ne_of_gt hnx
  have h_alg1 : -(x / ((n : ℝ) + x)) + 1 = (n : ℝ) / ((n : ℝ) + x) := by
    rw [eq_div_iff hnx0, add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hnx0]
    ring
  have h_ineq1 : (n : ℝ) / ((n : ℝ) + x) ≤ Real.exp (-(x / ((n : ℝ) + x))) := by
    rw [← h_alg1]
    exact Real.add_one_le_exp _
  have h_alg2 : (1 : ℝ) + x / (n : ℝ) = ((n : ℝ) + x) / (n : ℝ) := by
    rw [add_div, div_self hn0]
  have h_pos : 0 < 1 + x / (n : ℝ) := by
    rw [h_alg2]
    exact div_pos hnx hn
  have h_prod : ((n : ℝ) / ((n : ℝ) + x)) * (1 + x / (n : ℝ)) = 1 := by
    rw [h_alg2, ← mul_div_assoc, div_mul_cancel₀ _ hnx0, div_self hn0]
  have h_one_le : 1 ≤ Real.exp (-(x / ((n : ℝ) + x))) * (1 + x / (n : ℝ)) := by
    calc (1 : ℝ)
        = ((n : ℝ) / ((n : ℝ) + x)) * (1 + x / (n : ℝ)) := h_prod.symm
      _ ≤ Real.exp (-(x / ((n : ℝ) + x))) * (1 + x / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h_ineq1 h_pos.le
  have h_base : Real.exp (x / ((n : ℝ) + x)) ≤ 1 + x / (n : ℝ) := by
    have hzero : x / ((n : ℝ) + x) + -(x / ((n : ℝ) + x)) = 0 := by ring
    calc Real.exp (x / ((n : ℝ) + x))
        = Real.exp (x / ((n : ℝ) + x)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (x / ((n : ℝ) + x)) *
            (Real.exp (-(x / ((n : ℝ) + x))) * (1 + x / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h_one_le (Real.exp_pos _).le
      _ = (Real.exp (x / ((n : ℝ) + x)) * Real.exp (-(x / ((n : ℝ) + x)))) *
            (1 + x / (n : ℝ)) := (mul_assoc _ _ _).symm
      _ = Real.exp (x / ((n : ℝ) + x) + -(x / ((n : ℝ) + x))) * (1 + x / (n : ℝ)) := by
          rw [← Real.exp_add]
      _ = 1 + x / (n : ℝ) := by rw [hzero, Real.exp_zero, one_mul]
  calc Real.exp ((n : ℝ) * (x / ((n : ℝ) + x)))
      = (Real.exp (x / ((n : ℝ) + x))) ^ n := by rw [Real.exp_nat_mul]
    _ ≤ (1 + x / (n : ℝ)) ^ n := ht33pow_comparison (Real.exp_pos _).le h_base n
theorem tendsto_max_pow : ∀ x : ℝ,
    Tendsto (fun n : ℕ => (max (1 + x / (n : ℝ)) 0) ^ n) atTop (𝓝 (Real.exp x)) := by
  intro x
  have hdiv : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (|x| / ε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr ((le_max_right N 1).trans hn)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hNn : |x| / ε < (n : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm]
    exact (div_lt_iff₀ hε).mp hNn
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + x / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at h1
  have h2 : Tendsto (fun n : ℕ => x / (1 + x / (n : ℝ))) atTop (𝓝 (x / 1)) :=
    tendsto_const_nhds.div h1 one_ne_zero
  rw [div_one] at h2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (-x))
  have hev : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 0 < (n : ℝ) + x := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hmax : max (0 : ℝ) (-x) < (n : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr hn)
    exact ⟨(le_max_left _ _).trans_lt hmax,
      by linarith [(le_max_right (0 : ℝ) (-x)).trans_lt hmax]⟩
  have h_eq : (fun n : ℕ => x / (1 + x / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) * (x / ((n : ℝ) + x))) := by
    filter_upwards [hev] with n ⟨hn, _⟩
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn
    have h1nx : (1 : ℝ) + x / (n : ℝ) = ((n : ℝ) + x) / (n : ℝ) := by
      rw [add_div, div_self hn0]
    rw [h1nx, div_eq_mul_inv, inv_div, ← mul_div_assoc, mul_comm x (n : ℝ), mul_div_assoc]
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * (x / ((n : ℝ) + x))) atTop (𝓝 x) :=
    (tendsto_congr' h_eq).mp h2
  have h_lo_lim : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (x / ((n : ℝ) + x))))
      atTop (𝓝 (Real.exp x)) :=
    Real.continuous_exp.continuousAt.tendsto.comp h3
  have h_lo : (fun n : ℕ => Real.exp ((n : ℝ) * (x / ((n : ℝ) + x)))) ≤ᶠ[atTop]
      (fun n : ℕ => (max (1 + x / (n : ℝ)) 0) ^ n) := by
    filter_upwards [hev] with n ⟨hn, hnx⟩
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn
    have h_alg : (1 : ℝ) + x / (n : ℝ) = ((n : ℝ) + x) / (n : ℝ) := by
      rw [add_div, div_self hn0]
    have h_nonneg : 0 ≤ 1 + x / (n : ℝ) := by
      rw [h_alg]
      exact (div_pos hnx hn).le
    rw [max_eq_left h_nonneg]
    exact exp_le_one_plus_div_pow x hn hnx
  have h_hi : (fun n : ℕ => (max (1 + x / (n : ℝ)) 0) ^ n) ≤ᶠ[atTop]
      (fun _ : ℕ => Real.exp x) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact term_le_exp x hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim tendsto_const_nhds h_lo h_hi

/-- The exponential approximation to heat trace is valid for a summable heat series. -/
theorem trace_limit (eig : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hnonneg : ∀ j, 0 ≤ eig j) (htr : Summable fun j => Real.exp (-t * eig j)) :
    Tendsto (fun n : ℕ => ∑' j, (max (1 - t * eig j / n) 0) ^ n)
      atTop (𝓝 (∑' j, Real.exp (-t * eig j))) := by
  have hsub : ∀ j (n : ℕ), 1 - t * eig j / (n : ℝ) = 1 + (-t * eig j) / (n : ℝ) := by
    intro j n
    simp only [div_eq_mul_inv]
    ring
  refine tendsto_tsum_of_dominated_convergence htr ?_ ?_
  · intro j
    simp_rw [hsub j]
    exact tendsto_max_pow (-t * eig j)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) n), hsub j n]
    exact term_le_exp (-t * eig j) hn

end Drum
end
