-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Numerical lemmas adapted from Dave Goel, PolyaSums/Proofs/ElemCalculus.lean
-- and SmallNDirichlet.lean. Copyright (C) Dave Goel 2026--now.
-- Adapted material retains the Apache License 2.0. See third_party/PolyaSums/LICENSE-APACHE.
-- Changes for Drum include imports, namespace, extraction and visibility.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksTwo

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-! The two Gamma estimates in the proof of [Sums], Lemma 5.4, p. 13.
The upper range is proved by induction on dimension in steps of two. -/

private theorem rp (x : ℝ) (n : ℕ) (y : ℝ) (h : y = (n : ℝ)) : x ^ y = x ^ n := by
  rw [h, Real.rpow_natCast]

private theorem stirling_step {ν : ℝ} (hν : 12 ≤ ν)
    (h : (4 : ℝ) ^ ν * Real.Gamma (ν + 1) ^ 2 * ν ≤ (ν ^ 2 - 1) ^ ν) :
    (4 : ℝ) ^ (ν + 1) * Real.Gamma (ν + 1 + 1) ^ 2 * (ν + 1) ≤ ((ν + 1) ^ 2 - 1) ^ (ν + 1) := by
  have hν0 : 0 < ν := by linarith
  have hp : 0 < ν + 1 := by linarith
  have ha : 0 < ν ^ 2 - 1 := by nlinarith
  have hb : 0 < (ν + 1) ^ 2 - 1 := by nlinarith
  have hr0 : 0 ≤ (2 * ν + 1) / (ν ^ 2 - 1) := by positivity
  have hr : 2 / ν ≤ (2 * ν + 1) / (ν ^ 2 - 1) := by
    rw [div_le_div_iff₀ hν0 ha]
    nlinarith
  have b := one_add_mul_self_le_rpow_one_add (s := (2 * ν + 1) / (ν ^ 2 - 1)) (by linarith)
    (p := ν / 3) (by linarith)
  have b1 : (5 / 3 : ℝ) ≤ (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ (ν / 3) := by
    refine le_trans ?_ b
    have h1 : ν / 3 * (2 / ν) ≤ ν / 3 * ((2 * ν + 1) / (ν ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    have h2 : ν / 3 * (2 / ν) = 2 / 3 := by field_simp
    linarith
  have b2 : (125 / 27 : ℝ) ≤ (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν := by
    have h1 : (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν =
        ((1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ (ν / 3)) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      ring
    rw [h1]
    calc (125 / 27 : ℝ) = (5 / 3) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) b1 3
  have e1 : ((ν + 1) ^ 2 - 1) ^ (ν + 1) =
      (ν ^ 2 - 1) ^ ν * (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν * ((ν + 1) ^ 2 - 1) := by
    rw [Real.rpow_add_one hb.ne', ← Real.mul_rpow ha.le (by positivity)]
    congr 2
    field_simp
    ring
  have e2 : (4 : ℝ) ^ (ν + 1) = (4 : ℝ) ^ ν * 4 := Real.rpow_add_one (by norm_num) ν
  have hY : 0 < (ν ^ 2 - 1) ^ ν := Real.rpow_pos_of_pos ha _
  rw [e1, e2, Real.Gamma_add_one hp.ne']
  generalize (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν = C at b2 ⊢
  generalize (ν ^ 2 - 1) ^ ν = Y at h hY ⊢
  generalize Real.Gamma (ν + 1) = G at h ⊢
  generalize (4 : ℝ) ^ ν = X at h ⊢
  have k1 : 4 * (ν + 1) ^ 3 ≤ 125 / 27 * ((ν + 1) ^ 2 - 1) * ν := by
    obtain ⟨t, rfl⟩ : ∃ t, ν = 12 + t := ⟨ν - 12, by ring⟩
    have ht : 0 ≤ t := by linarith
    nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
  refine le_of_mul_le_mul_right ?_ hν0
  calc X * 4 * ((ν + 1) * G) ^ 2 * (ν + 1) * ν = 4 * (ν + 1) ^ 3 * (X * G ^ 2 * ν) := by ring
    _ ≤ 4 * (ν + 1) ^ 3 * Y := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 125 / 27 * ((ν + 1) ^ 2 - 1) * ν * Y := mul_le_mul_of_nonneg_right k1 hY.le
    _ = 125 / 27 * (((ν + 1) ^ 2 - 1) * ν * Y) := by ring
    _ ≤ C * (((ν + 1) ^ 2 - 1) * ν * Y) := mul_le_mul_of_nonneg_right b2 (by positivity)
    _ = Y * C * ((ν + 1) ^ 2 - 1) * ν := by ring

private theorem stirling_base_12 :
    (4 : ℝ) ^ (12 : ℝ) * Real.Gamma (12 + 1) ^ 2 * 12 ≤ ((12 : ℝ) ^ 2 - 1) ^ (12 : ℝ) := by
  have g : Real.Gamma (12 + 1) = 479001600 := by
    have h := Real.Gamma_nat_eq_factorial 12
    rw [show ((12 : ℕ) : ℝ) = 12 by norm_num] at h
    rw [h]
    norm_num [Nat.factorial]
  rw [g, rp 4 12 12 (by norm_num), rp _ 12 12 (by norm_num)]
  norm_num

private theorem stirling_base_25 :
    (4 : ℝ) ^ (25 / 2 : ℝ) * Real.Gamma (25 / 2 + 1) ^ 2 * (25 / 2) ≤
      ((25 / 2 : ℝ) ^ 2 - 1) ^ (25 / 2 : ℝ) := by
  have g : Real.Gamma (25 / 2 + 1) = 7905853580625 * Real.sqrt Real.pi / 2 ^ 13 := by
    have h := Real.Gamma_nat_add_half 13
    have hdf : Nat.doubleFactorial (2 * 13 - 1) = 7905853580625 := by
      norm_num [Nat.doubleFactorial]
    rw [hdf] at h
    rw [show (25 : ℝ) / 2 + 1 = ((13 : ℕ) : ℝ) + 1 / 2 by norm_num, h]
    norm_num
  have p4 : (4 : ℝ) ^ (25 / 2 : ℝ) = 2 ^ 25 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num), rp 2 25 _ (by norm_num)]
  have p5 : ((25 / 2 : ℝ) ^ 2 - 1) ^ (25 / 2 : ℝ) =
      (621 / 4 : ℝ) ^ 12 * Real.sqrt (621 / 4) := by
    rw [show (25 / 2 : ℝ) ^ 2 - 1 = 621 / 4 by norm_num,
      show (25 / 2 : ℝ) = ((12 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have p6 : (12 : ℝ) ≤ Real.sqrt (621 / 4) := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hpi := Real.pi_lt_d2
  rw [g, p4, p5, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  calc (2 : ℝ) ^ 25 * (7905853580625 ^ 2 * Real.pi / (2 ^ 13) ^ 2) * (25 / 2)
      ≤ (2 : ℝ) ^ 25 * (7905853580625 ^ 2 * 3.15 / (2 ^ 13) ^ 2) * (25 / 2) := by gcongr
    _ ≤ (621 / 4 : ℝ) ^ 12 * 12 := by norm_num
    _ ≤ (621 / 4 : ℝ) ^ 12 * Real.sqrt (621 / 4) := mul_le_mul_of_nonneg_left p6 (by positivity)

private theorem stirling_all : ∀ m : ℕ,
    (4 : ℝ) ^ (((m + 24 : ℕ) : ℝ) / 2) * Real.Gamma (((m + 24 : ℕ) : ℝ) / 2 + 1) ^ 2 *
      (((m + 24 : ℕ) : ℝ) / 2) ≤ ((((m + 24 : ℕ) : ℝ) / 2) ^ 2 - 1) ^ (((m + 24 : ℕ) : ℝ) / 2)
  | 0 => by
    rw [show ((0 + 24 : ℕ) : ℝ) / 2 = 12 by norm_num]
    exact stirling_base_12
  | 1 => by
    rw [show ((1 + 24 : ℕ) : ℝ) / 2 = 25 / 2 by norm_num]
    exact stirling_base_25
  | (m + 2) => by
    have ih := stirling_all m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h := stirling_step (ν := ((m + 24 : ℕ) : ℝ) / 2) (by push_cast; linarith) ih
    rw [show ((m + 2 + 24 : ℕ) : ℝ) / 2 = ((m + 24 : ℕ) : ℝ) / 2 + 1 by push_cast; ring]
    exact h
/-- Stirling upper bound for `d ≥ 24` (Proof of Lemma 5.4):
with `ν = d / 2`, `4 Γ(ν+1)^{2/ν} ν^{1/ν} ≤ (ν - 1)(ν + 1)`. -/
theorem stirling_gamma_upper_d24 (d : ℕ) (hd : 24 ≤ d) :
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ (ν - 1) * (ν + 1) := by
  intro ν
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 24 := ⟨d - 24, by omega⟩
  have h : (4 : ℝ) ^ ν * Real.Gamma (ν + 1) ^ 2 * ν ≤ (ν ^ 2 - 1) ^ ν := stirling_all m
  have hν : 12 ≤ ν := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    show (12 : ℝ) ≤ ((m + 24 : ℕ) : ℝ) / 2
    push_cast
    linarith
  clear_value ν
  have hν0 : 0 < ν := by linarith
  have ha : 0 < ν ^ 2 - 1 := by nlinarith
  have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : (0 : ℝ) < 4 ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (0 : ℝ) ≤ 1 / ν := by positivity
  have h2 := Real.rpow_le_rpow (by positivity) h hinv
  have hνν : ν * (1 / ν) = 1 := by field_simp
  rw [Real.mul_rpow (by positivity) hν0.le, Real.mul_rpow h4.le (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul ha.le, hνν, Real.rpow_one, Real.rpow_one,
    ← Real.rpow_natCast_mul hG.le, show ((2 : ℕ) : ℝ) * (1 / ν) = 2 / ν by push_cast; ring] at h2
  refine h2.trans (le_of_eq ?_)
  ring

private lemma gamma_half_add_one_odd (m : ℕ) :
    Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2 + 1) =
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) * Real.sqrt Real.pi := by
  induction m with
  | zero =>
    have h1 : (((2 * 0 + 1 : ℕ) : ℝ) / 2 + 1) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    norm_num [Nat.doubleFactorial]
  | succ k ih =>
    have h1 : (((2 * (k + 1) + 1 : ℕ) : ℝ) / 2 + 1) =
        ((((2 * k + 1 : ℕ) : ℝ) / 2 + 1) + 1) := by push_cast; ring
    rw [h1, Real.Gamma_add_one (by positivity), ih]
    have hcoeff : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (((2 * k + 3 : ℕ) : ℝ) / 2) := by
      push_cast; ring
    rw [hcoeff]
    have hdf : Nat.doubleFactorial (2 * (k + 1) + 1) =
        (2 * k + 3) * Nat.doubleFactorial (2 * k + 1) := by
      change Nat.doubleFactorial ((2 * k + 1) + 2) = (2 * k + 3) * Nat.doubleFactorial (2 * k + 1)
      rw [Nat.doubleFactorial_add_two]
    rw [hdf]
    push_cast
    rw [pow_succ]
    ring

private lemma gamma_half_add_one_even (m : ℕ) :
    Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1) = (Nat.factorial m : ℝ) := by
  have h1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = (m : ℝ) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_nat_eq_factorial]

private lemma lemma_5_4_even_check (m : ℕ) (hm : 1 ≤ m)
    (hcheck : (Nat.factorial m) ^ 4 * m ^ 2 ≤ m ^ (2 * m) * (m + 1) ^ m) :
    let d : ℕ := 2 * m
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ 4 * ν * Real.sqrt (ν + 1) := by
  intro d ν
  have hν_eq : ν = (m : ℝ) := by dsimp [ν, d]; push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hgam : Real.Gamma (ν + 1) = (Nat.factorial m : ℝ) := by
    dsimp [ν, d]; exact gamma_half_add_one_even m
  have hrhs_nn : 0 ≤ ν * Real.sqrt (ν + 1) := by positivity
  suffices h : Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ ν * Real.sqrt (ν + 1) by linarith
  refine le_of_pow_le_pow_left₀ (by omega : 2 * m ≠ 0) hrhs_nn ?_
  rw [mul_pow, ← Real.rpow_natCast (Real.Gamma (ν + 1) ^ (2 / ν)),
      ← Real.rpow_natCast (ν ^ (1 / ν)),
      ← Real.rpow_mul (by rw [hgam]; positivity),
      ← Real.rpow_mul (by rw [hν_eq]; positivity)]
  have hexp1 : (2 / ν) * ((2 * m : ℕ) : ℝ) = (4 : ℕ) := by
    rw [hν_eq]; push_cast; field_simp [ne_of_gt hm_pos]; ring
  have hexp2 : (1 / ν) * ((2 * m : ℕ) : ℝ) = (2 : ℕ) := by
    rw [hν_eq]; push_cast; field_simp [ne_of_gt hm_pos]
  rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_natCast, hgam, hν_eq]
  rw [mul_pow]
  have hsq : (Real.sqrt ((m : ℝ) + 1)) ^ (2 * m) = ((m : ℝ) + 1) ^ m := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  rw [hsq]
  exact_mod_cast hcheck

private lemma lemma_5_4_odd_check (m : ℕ) (hm : 1 ≤ m)
    (hcheck : ((Nat.doubleFactorial (2 * m + 1) : ℚ) / (2 : ℚ) ^ (m + 1)) ^ 8 *
        (987 / 100 : ℚ) ^ 2 * (((2 * m + 1 : ℕ) : ℚ) / 2) ^ 4 ≤
      (((2 * m + 1 : ℕ) : ℚ) / 2) ^ (2 * (2 * m + 1)) *
        ((((2 * m + 1 : ℕ) : ℚ) / 2) + 1) ^ (2 * m + 1)) :
    let d : ℕ := 2 * m + 1
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ 4 * ν * Real.sqrt (ν + 1) := by
  intro d ν
  have hν_pos : 0 < ν := by dsimp [ν, d]; positivity
  have hgam : Real.Gamma (ν + 1) =
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) * Real.sqrt Real.pi := by
    dsimp [ν, d]; exact gamma_half_add_one_odd m
  have hrhs_nn : 0 ≤ ν * Real.sqrt (ν + 1) := by positivity
  suffices h : Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ ν * Real.sqrt (ν + 1) by linarith
  refine le_of_pow_le_pow_left₀ (by omega : 2 * d ≠ 0) hrhs_nn ?_
  rw [mul_pow, ← Real.rpow_natCast (Real.Gamma (ν + 1) ^ (2 / ν)),
      ← Real.rpow_natCast (ν ^ (1 / ν)),
      ← Real.rpow_mul (by rw [hgam]; positivity),
      ← Real.rpow_mul (le_of_lt hν_pos)]
  have hexp1 : (2 / ν) * ((2 * d : ℕ) : ℝ) = (8 : ℕ) := by
    dsimp [ν]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
  have hexp2 : (1 / ν) * ((2 * d : ℕ) : ℝ) = (4 : ℕ) := by
    dsimp [ν]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
  rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  have hsq : (Real.sqrt (ν + 1)) ^ (2 * d) = (ν + 1) ^ d := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hgam8 : Real.Gamma (ν + 1) ^ 8 ≤
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) ^ 8 *
        (987 / 100 : ℝ) ^ 2 := by
    rw [hgam, mul_pow]
    have hpi8 : (Real.sqrt Real.pi) ^ 8 = (Real.pi ^ 2) ^ 2 := by
      have hsqpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      calc (Real.sqrt Real.pi) ^ 8 = ((Real.sqrt Real.pi) ^ 2) ^ 4 := by ring
        _ = Real.pi ^ 4 := by rw [hsqpi]
        _ = (Real.pi ^ 2) ^ 2 := by ring
    rw [hpi8]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi2 : Real.pi ^ 2 ≤ 987 / 100 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg Real.pi]
  have hcast :
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) ^ 8 *
          (987 / 100 : ℝ) ^ 2 * ν ^ 4 ≤
        ν ^ (2 * d) * (ν + 1) ^ d := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hcheck
    dsimp [ν, d]
    push_cast at hq ⊢
    exact hq
  exact le_trans (mul_le_mul_of_nonneg_right hgam8 (by positivity)) hcast

theorem G_nu_le_watson (d : ℕ) (hd2 : 2 ≤ d) (hd23 : d ≤ 23) :
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ 4 * ν * Real.sqrt (ν + 1) := by
  interval_cases d
  · exact lemma_5_4_even_check 1 (by omega) (by decide)
  · exact lemma_5_4_odd_check 1 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 2 (by omega) (by decide)
  · exact lemma_5_4_odd_check 2 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 3 (by omega) (by decide)
  · exact lemma_5_4_odd_check 3 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 4 (by omega) (by decide)
  · exact lemma_5_4_odd_check 4 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 5 (by omega) (by decide)
  · exact lemma_5_4_odd_check 5 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 6 (by omega) (by decide)
  · exact lemma_5_4_odd_check 6 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 7 (by omega) (by decide)
  · exact lemma_5_4_odd_check 7 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 8 (by omega) (by decide)
  · exact lemma_5_4_odd_check 8 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 9 (by omega) (by decide)
  · exact lemma_5_4_odd_check 9 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 10 (by omega) (by decide)
  · exact lemma_5_4_odd_check 10 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 11 (by omega) (by decide)
  · exact lemma_5_4_odd_check 11 (by omega) (by norm_num [Nat.doubleFactorial])

end PowerRanks
end Drum
