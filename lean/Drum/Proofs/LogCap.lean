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

private def fJ (d : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range d, (Real.sqrt x) ^ k) / (1 + Real.sqrt x)

private def J (d : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, fJ d x

private lemma continuous_sum_sqrt_pow (d : ℕ) :
    Continuous (fun x : ℝ => ∑ k ∈ Finset.range d, (Real.sqrt x) ^ k) := by
  induction d with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact continuous_const
  | succ n ih =>
    have h : (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (Real.sqrt x) ^ k) =
        fun x => (∑ k ∈ Finset.range n, (Real.sqrt x) ^ k) + (Real.sqrt x) ^ n := by
      funext x
      exact Finset.sum_range_succ (fun k => (Real.sqrt x) ^ k) n
    rw [h]
    exact ih.add (Real.continuous_sqrt.pow n)

private lemma continuous_fJ (d : ℕ) : Continuous (fJ d) := by
  unfold fJ
  exact (continuous_sum_sqrt_pow d).div
    (continuous_const.add Real.continuous_sqrt)
    (fun x => by linarith [Real.sqrt_nonneg x])

private lemma rpow_half_nat (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((d : ℝ) / 2) = (Real.sqrt x) ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

private lemma sum_geom_mul_one_sub (u : ℝ) (d : ℕ) :
    (∑ k ∈ Finset.range d, u ^ k) * (1 - u) = 1 - u ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma fJ_eq_div (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    fJ d x = (1 - x ^ ((d : ℝ) / 2)) / (1 - x) := by
  unfold fJ
  rw [rpow_half_nat d hx0]
  have h1 : 1 + Real.sqrt x ≠ 0 := by linarith [Real.sqrt_nonneg x]
  have h2 : 1 - x ≠ 0 := by linarith
  rw [div_eq_div_iff h1 h2]
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
  have hgeom := sum_geom_mul_one_sub (Real.sqrt x) d
  calc (∑ k ∈ Finset.range d, (Real.sqrt x) ^ k) * (1 - x)
      = (∑ k ∈ Finset.range d, (Real.sqrt x) ^ k) * (1 - (Real.sqrt x) ^ 2) := by rw [hsq]
    _ = ((∑ k ∈ Finset.range d, (Real.sqrt x) ^ k) * (1 - Real.sqrt x)) * (1 + Real.sqrt x) := by
        ring
    _ = (1 - (Real.sqrt x) ^ d) * (1 + Real.sqrt x) := by rw [hgeom]

private lemma pow_le_one_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ n : ℕ, u ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := pow_le_one_nonneg hu0 hu1 n
    nlinarith

private lemma two_mul_sum_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ d : ℕ, 2 ≤ d → 2 * (∑ k ∈ Finset.range d, u ^ k) ≤ (d : ℝ) * (1 + u) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, Nat.cast_ofNat]
    exact le_rfl
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hpow1 : u ^ n ≤ 1 := pow_le_one_nonneg hu0 hu1 n
    have hpowu : u ^ n ≤ u := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [pow_succ]
      have hm : u ^ m ≤ 1 := pow_le_one_nonneg hu0 hu1 m
      nlinarith
    linarith

private lemma fJ_le (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fJ d x ≤ (d : ℝ) / 2 := by
  unfold fJ
  have hu0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hu1 : Real.sqrt x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx.2
  have hpos : 0 < 1 + Real.sqrt x := by linarith
  rw [div_le_iff₀ hpos]
  linarith [two_mul_sum_pow_le hu0 hu1 d hd]

private lemma J_two : J 2 = 1 := by
  unfold J
  have hfg : Set.EqOn (fJ 2) (fun _ => (1 : ℝ)) (Set.uIcc 0 1) := by
    intro x _
    unfold fJ
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]
    have hpos : (1 : ℝ) + Real.sqrt x ≠ 0 := by linarith [Real.sqrt_nonneg x]
    exact div_self hpos
  rw [intervalIntegral.integral_congr hfg, intervalIntegral.integral_const]
  norm_num

private lemma fJ_succ_sub (d : ℕ) (x : ℝ) :
    fJ (d + 1) x - fJ d x = (Real.sqrt x) ^ d / (1 + Real.sqrt x) := by
  unfold fJ
  rw [Finset.sum_range_succ, add_div]
  ring

private lemma J_succ_sub (d : ℕ) :
    J (d + 1) - J d = ∫ x in (0 : ℝ)..1, (Real.sqrt x) ^ d / (1 + Real.sqrt x) := by
  unfold J
  rw [← intervalIntegral.integral_sub ((continuous_fJ (d + 1)).intervalIntegrable 0 1)
        ((continuous_fJ d).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr (fun x _ => fJ_succ_sub d x)

private lemma integral_sqrt_pow (d : ℕ) :
    ∫ x in (0 : ℝ)..1, (Real.sqrt x) ^ d = 1 / ((d : ℝ) / 2 + 1) := by
  have hcongr : Set.EqOn (fun x : ℝ => (Real.sqrt x) ^ d)
      (fun x : ℝ => x ^ ((d : ℝ) / 2)) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact (rpow_half_nat d hx.1).symm
  rw [intervalIntegral.integral_congr hcongr]
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (d : ℝ) / 2))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith : (d : ℝ) / 2 + 1 ≠ 0)]
  ring

private lemma J_step_lower (n : ℕ) :
    1 / (2 * ((n : ℝ) / 2 + 1)) +
      1 / (8 * ((n : ℝ) / 2 + 1) * (((n : ℝ) / 2 + 1) + 1)) ≤
    J (n + 1) - J n := by
  rw [J_succ_sub n]
  let g : ℝ → ℝ := fun x =>
    (5 / 8 : ℝ) * (Real.sqrt x) ^ n - (1 / 8 : ℝ) * (Real.sqrt x) ^ (n + 2)
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_sqrt.pow n)).sub
      (continuous_const.mul (Real.continuous_sqrt.pow (n + 2)))
  have hh_cont : Continuous (fun x => (Real.sqrt x) ^ n / (1 + Real.sqrt x)) :=
    (Real.continuous_sqrt.pow n).div (continuous_const.add Real.continuous_sqrt)
      (fun x => by linarith [Real.sqrt_nonneg x])
  have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      g x ≤ (Real.sqrt x) ^ n / (1 + Real.sqrt x) := by
    intro x _
    set u : ℝ := Real.sqrt x
    have hu : 0 ≤ u := Real.sqrt_nonneg x
    have hgx : g x = u ^ n * (5 / 8 - u ^ 2 / 8) := by
      dsimp only [g, u]
      rw [pow_add]
      ring
    have hpoly : 1 - (5 / 8 - u ^ 2 / 8) * (1 + u) = (1 - u) ^ 2 * (3 + u) / 8 := by ring
    have hpoly_nn : 0 ≤ (1 - u) ^ 2 * (3 + u) / 8 := by positivity
    have hmul : (5 / 8 - u ^ 2 / 8) * (1 + u) ≤ 1 := by linarith
    have hdiv : 5 / 8 - u ^ 2 / 8 ≤ 1 / (1 + u) :=
      (le_div_iff₀ (by linarith : 0 < 1 + u)).2 hmul
    rw [hgx]
    calc u ^ n * (5 / 8 - u ^ 2 / 8)
        ≤ u ^ n * (1 / (1 + u)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = u ^ n / (1 + u) := by ring
  have hint_g : ∫ x in (0 : ℝ)..1, g x =
      5 / 8 * (1 / ((n : ℝ) / 2 + 1)) - 1 / 8 * (1 / (((n + 2 : ℕ) : ℝ) / 2 + 1)) := by
    have hc1 : Continuous (fun x : ℝ => (5 / 8 : ℝ) * (Real.sqrt x) ^ n) :=
      continuous_const.mul (Real.continuous_sqrt.pow n)
    have hc2 : Continuous (fun x : ℝ => (1 / 8 : ℝ) * (Real.sqrt x) ^ (n + 2)) :=
      continuous_const.mul (Real.continuous_sqrt.pow (n + 2))
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_sqrt_pow n, integral_sqrt_pow (n + 2)]
  have halg : 1 / (2 * ((n : ℝ) / 2 + 1)) +
      1 / (8 * ((n : ℝ) / 2 + 1) * (((n : ℝ) / 2 + 1) + 1)) =
      5 / 8 * (1 / ((n : ℝ) / 2 + 1)) - 1 / 8 * (1 / (((n + 2 : ℕ) : ℝ) / 2 + 1)) := by
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) / 2 + 1 + 1 := by positivity
    have h3 : (0 : ℝ) < ((n : ℝ) + 2) / 2 + 1 := by positivity
    field_simp
    ring
  calc 1 / (2 * ((n : ℝ) / 2 + 1)) +
        1 / (8 * ((n : ℝ) / 2 + 1) * (((n : ℝ) / 2 + 1) + 1))
      = ∫ x in (0 : ℝ)..1, g x := by rw [hint_g, halg]
    _ ≤ ∫ x in (0 : ℝ)..1, (Real.sqrt x) ^ n / (1 + Real.sqrt x) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hg_cont.intervalIntegrable 0 1) (hh_cont.intervalIntegrable 0 1) hle

private lemma log_step_upper {q : ℝ} (hq : 2 ≤ q) :
    Real.log ((q + 1 / 2) / 2) - Real.log (q / 2) +
      ((1 / 2 - (q + 1 / 2)⁻¹) / 3 - (1 / 2 - q⁻¹) / 3) ≤
    1 / (2 * q) + 1 / (8 * q * (q + 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q + 1 / 2 := by linarith
  have hq2 : 0 < q + 1 := by linarith
  set t : ℝ := 1 / (2 * q)
  have ht : 0 < t := by positivity
  set s : ℝ := Real.sqrt (1 + t)
  have hs_sq : s ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  have hlog_eq : Real.log ((q + 1 / 2) / 2) - Real.log (q / 2) = Real.log (1 + t) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    dsimp only [t]
    field_simp
  have hlog_le : Real.log (1 + t) ≤ 2 * (s - 1) := by
    have h1 : Real.log (1 + t) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]
      push_cast
      rfl
    rw [h1]
    linarith [Real.log_le_sub_one_of_pos hs0]
  have hsqrt_le : 2 * (s - 1) ≤ t - t ^ 2 / (4 * (1 + t)) := by
    have hdiff : (t - t ^ 2 / (4 * (1 + t))) - 2 * (s - 1) =
        (s - 1) ^ 3 * (3 * s + 1) / (4 * s ^ 2) := by
      have ht_eq : t = s ^ 2 - 1 := by linarith
      have h1t : 1 + t = s ^ 2 := hs_sq.symm
      rw [h1t, ht_eq]
      field_simp
      ring
    have hnn : 0 ≤ (s - 1) ^ 3 * (3 * s + 1) / (4 * s ^ 2) := by
      have hs1' : 0 ≤ s - 1 := by linarith
      positivity
    linarith
  have ht_term : t ^ 2 / (4 * (1 + t)) = 1 / (16 * q * (q + 1 / 2)) := by
    dsimp only [t]
    have h1t : (0 : ℝ) < 1 + 1 / (2 * q) := by positivity
    field_simp
    ring
  have halg : (1 / (2 * q) - 1 / (16 * q * (q + 1 / 2))) +
      ((1 / 2 - (q + 1 / 2)⁻¹) / 3 - (1 / 2 - q⁻¹) / 3) ≤
      1 / (2 * q) + 1 / (8 * q * (q + 1)) := by
    have hdiff : (1 / (2 * q) + 1 / (8 * q * (q + 1))) -
        ((1 / (2 * q) - 1 / (16 * q * (q + 1 / 2))) +
          ((1 / 2 - (q + 1 / 2)⁻¹) / 3 - (1 / 2 - q⁻¹) / 3)) =
        (q - 2) / (48 * q * (q + 1 / 2) * (q + 1)) := by
      field_simp
      ring
    have hnn : 0 ≤ (q - 2) / (48 * q * (q + 1 / 2) * (q + 1)) := by
      have hq2' : 0 ≤ q - 2 := by linarith
      positivity
    linarith
  have ht_def : t = 1 / (2 * q) := rfl
  linarith

private lemma J_lower (d : ℕ) (hd : 2 ≤ d) :
    1 + Real.log (((d : ℝ) / 2 + 1) / 2) + (1 / 2 - ((d : ℝ) / 2 + 1)⁻¹) / 3 ≤ J d := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [J_two]
    have h1 : (((2 : ℕ) : ℝ) / 2 + 1) / 2 = 1 := by norm_num
    rw [h1, Real.log_one]
    norm_num
  | succ n hn ih =>
    set q : ℝ := (n : ℝ) / 2 + 1
    have hq : 2 ≤ q := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [q]
      linarith
    have hq' : ((n + 1 : ℕ) : ℝ) / 2 + 1 = q + 1 / 2 := by
      dsimp only [q]
      push_cast
      ring
    rw [hq']
    have hstep : 1 / (2 * q) + 1 / (8 * q * (q + 1)) ≤ J (n + 1) - J n := J_step_lower n
    have hlog := log_step_upper hq
    linarith

private lemma integral_inv_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∫ x in (0 : ℝ)..z, 1 / (1 - x) = -Real.log (1 - z) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 z,
      HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 / (1 - x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hz0] at hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((0 - 1) / (1 - x)) x :=
      hd1.log hx1
    convert hd2.neg using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ => 1 / (1 - x)) (Set.uIcc 0 z) := by
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_
    intro x hx
    rw [Set.uIcc_of_le hz0] at hx
    linarith [hx.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [Real.log_one]

private lemma log_twenty_lt_three : Real.log 20 < 3 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2 : (2.718 : ℝ) * 2.718 < Real.exp 1 * Real.exp 1 := by nlinarith
  have h3 : (2.718 : ℝ) * 2.718 * 2.718 < Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    calc (2.718 : ℝ) * 2.718 * 2.718
        < (Real.exp 1 * Real.exp 1) * 2.718 := by linarith
      _ < (Real.exp 1 * Real.exp 1) * Real.exp 1 :=
          mul_lt_mul_of_pos_left h1 (mul_pos hpos hpos)
  have h0 : (20 : ℝ) < (2.718 : ℝ) * 2.718 * 2.718 := by norm_num
  have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h20 : (20 : ℝ) < Real.exp 3 := by linarith
  calc Real.log 20 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) h20
    _ = 3 := Real.log_exp 3

/-- The capped logarithmic integral from Section 6 at the physical half-integer dimensions. -/
theorem cap_integral (d : ℕ) (hd : 2 ≤ d) :
    let ν := (d : ℝ) / 2
    let h := (ν + 1)⁻¹
    (∫ E in (0 : ℝ)..(1 - h/10), E ^ ν / (1-E)) < 1.934 + 0.234*h := by
  dsimp only
  set ν : ℝ := (d : ℝ) / 2
  set q : ℝ := ν + 1
  set h : ℝ := q⁻¹
  set z : ℝ := 1 - h / 10
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hν : 1 ≤ ν := by dsimp only [ν]; linarith
  have hq : 2 ≤ q := by dsimp only [q]; linarith
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := inv_pos.2 hq0
  have hh_mul : h * q = 1 := inv_mul_cancel₀ (ne_of_gt hq0)
  have hh_le : h ≤ 1 / 2 := by nlinarith
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith
  have hz1 : z < 1 := by dsimp only [z]; linarith
  have hcont1 : ContinuousOn (fun E : ℝ => 1 / (1 - E)) (Set.uIcc 0 z) := by
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_
    intro E hE
    rw [Set.uIcc_of_le hz0] at hE
    linarith [hE.2]
  have hsplit : (∫ E in (0 : ℝ)..z, E ^ ν / (1 - E)) =
      (∫ E in (0 : ℝ)..z, 1 / (1 - E)) - (∫ E in (0 : ℝ)..z, fJ d E) := by
    rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable
          ((continuous_fJ d).intervalIntegrable 0 z)]
    refine intervalIntegral.integral_congr ?_
    intro E hE
    rw [Set.uIcc_of_le hz0] at hE
    have hE1 : E < 1 := by linarith [hE.2]
    dsimp only
    rw [fJ_eq_div d hE.1 hE1]
    dsimp only [ν]
    ring
  have hlog_int : ∫ E in (0 : ℝ)..z, 1 / (1 - E) = Real.log (10 * q) := by
    rw [integral_inv_one_sub hz0 hz1]
    have h1z : 1 - z = (10 * q)⁻¹ := by
      dsimp only [z, h]
      field_simp
      ring
    rw [h1z, Real.log_inv, neg_neg]
  have hJ_split : (∫ E in (0 : ℝ)..z, fJ d E) + (∫ E in z..1, fJ d E) = J d :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_fJ d).intervalIntegrable 0 z)
      ((continuous_fJ d).intervalIntegrable z 1)
  have htail : (∫ E in z..1, fJ d E) ≤ ν * (h / 10) := by
    have hle : ∀ x ∈ Set.Icc z 1, fJ d x ≤ ν := fun x hx =>
      fJ_le d hd ⟨by linarith [hx.1], hx.2⟩
    calc (∫ E in z..1, fJ d E)
        ≤ ∫ _ in z..1, ν :=
          intervalIntegral.integral_mono_on (le_of_lt hz1)
            ((continuous_fJ d).intervalIntegrable z 1)
            ((continuous_const : Continuous (fun _ : ℝ => ν)).intervalIntegrable z 1) hle
      _ = (1 - z) * ν := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = ν * (h / 10) := by dsimp only [z]; ring
  have htail' : ν * (h / 10) = 1 / 10 - h / 10 := by
    have h1 : ν * (h / 10) = (h * q - h) / 10 := by
      dsimp only [q]
      ring
    rw [h1, hh_mul]
    ring
  have hJ_lb : 1 + Real.log (q / 2) + (1 / 2 - h) / 3 ≤ J d := J_lower d hd
  have hlog20_eq : Real.log (10 * q) - Real.log (q / 2) = Real.log 20 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hlog20_lt : Real.log 20 < 3 := log_twenty_lt_three
  linarith

end Drum
end
