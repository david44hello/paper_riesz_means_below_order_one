-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksSums

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

open intervalIntegral

private theorem trap_aux {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ)
    (hc : ∀ x ∈ Icc a (a + 1), f x ≤ (a + 1 - x) * f a + (x - a) * f (a + 1)) :
    (∫ x in a..a+1, f x) ≤ (f a + f (a + 1)) / 2 := by
  let g (x : ℝ) := (a + 1 - x) * f a + (x - a) * f (a + 1)
  refine (integral_mono_on (by linarith : a ≤ a + 1) (hf.intervalIntegrable _ _)
    (show IntervalIntegrable g volume _ _ from (by unfold g; fun_prop : Continuous g).intervalIntegrable _ _) hc).trans_eq ?_
  unfold g
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
  · simp only [smul_eq_mul]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem trapezoid {f : ℝ → ℝ} (hf : Continuous f) (hc : ConvexOn ℝ (Ici 0) f) (n : ℕ) :
    (∫ x in (0 : ℝ)..n, f x) ≤
      (∑ j ∈ Finset.range n, f ((j : ℝ) + 1)) + (f 0 - f n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := trap_aux hf n (by
      intro x hx
      have h := hc.2 (show (n : ℝ) ∈ Ici 0 by simp)
        (show (n : ℝ) + 1 ∈ Ici 0 by simp; positivity)
        (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1) (by ring)
      simp only [smul_eq_mul] at h
      rwa [show ((n : ℝ) + 1 - x) * n + (x - n) * (n + 1) = x by ring] at h)
    rw [Nat.cast_succ, Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (n : ℝ)) (hf.intervalIntegrable _ _)]
    linarith only [ht, ih]

theorem P_cont (hd : 2 ≤ d) (U : Set (Euc d)) : Continuous (predict U) := by
  unfold predict
  fun_prop (disch := positivity)

theorem P_concave (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    ConcaveOn ℝ (Ici 0) (predict U) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hp := Real.concaveOn_rpow (by positivity : (0 : ℝ) ≤ 2 / d)
    ((div_le_one hd0).mpr hd')
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := hp.2 (div_nonneg hx (M_pos hU).le) (div_nonneg hy (M_pos hU).le) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  rw [show a * (x / M U) + b * (y / M U) = (a * x + b * y) / M U by ring] at hc
  exact hc

theorem integral_ratio_pow {a m p : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hp : 0 < p) :
    (∫ x in (0 : ℝ)..a, (x / m) ^ p) = a * (a / m) ^ p / (p + 1) := by
  have hi : (∫ x in (0 : ℝ)..a, (x / m) ^ p) = ∫ x in (0 : ℝ)..a, x ^ p / m ^ p := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    exact fun x hx => Real.div_rpow hx.1 hm.le p
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rw [hi, intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by positivity), sub_zero, Real.div_rpow ha.le hm.le,
    Real.rpow_add_one ha.ne']
  ring

theorem P_integral (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..t, predict U x) = t * predict U t * (1 - h d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  change (∫ x in (0 : ℝ)..t, (x / M U) ^ (2 / (d : ℝ))) = _
  rw [integral_ratio_pow ht (M_pos hU) (by positivity)]
  change t * predict U t / (2 / (d : ℝ) + 1) = _
  unfold h; field_simp; ring

theorem P_zero (hd : 2 ≤ d) (U : Set (Euc d)) : predict U 0 = 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [predict, zero_div, Real.zero_rpow (by positivity)]

theorem P_sum (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (n : ℕ) :
    ∑ j ∈ Finset.range n, predict U ((j : ℝ) + 1) ≤
      n * predict U n * (1 - h d) + predict U n / 2 := by
  have ht := trapezoid (P_cont hd U).neg (P_concave hd hU).neg n
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, intervalIntegral.integral_neg,
    P_integral hd hU (Nat.cast_nonneg n), P_zero hd] at ht
  linarith


theorem integral_deficit (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    (∫ t in (0 : ℝ)..M U, 1 - predict U t) = X U := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((P_cont hd U).intervalIntegrable _ _),
    intervalIntegral.integral_const, P_integral hd hU (M_pos hU).le]
  simp only [smul_eq_mul, P_M U hU, X]
  ring

theorem G_one (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    A U - 1 / 2 ≤ G U 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M U)
  have hp : 1 ≤ predict U n := by
    simpa only [P_M U hU] using P_mono hU (M_pos hU).le (Nat.cast_nonneg n) hn.le
  let f := fun t => max (1 - predict U t) 0
  have hf : Continuous f := (continuous_const.sub (P_cont hd U)).max continuous_const
  have hc : ConvexOn ℝ (Ici 0) f := by
    have h1 : ConvexOn ℝ (Ici (0 : ℝ)) (fun t => 1 - predict U t) :=
      by
        refine ⟨convex_Ici _, ?_⟩
        intro x hx y hy a b ha hb hab
        have hxy := (P_concave hd hU).2 hx hy ha hb hab
        simp only [smul_eq_mul] at hxy ⊢
        linarith only [hxy, hab]
    exact h1.sup (convexOn_const _ (convex_Ici _))
  have ht := trapezoid hf hc n
  have hi : X U ≤ ∫ t in (0 : ℝ)..n, f t := by
    rw [← integral_deficit hd hU]
    exact (integral_mono_on (M_pos hU).le
      ((continuous_const.sub (P_cont hd U)).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun t _ => le_max_left _ _).trans
        (integral_mono_interval le_rfl (M_pos hU).le hn.le
          (Filter.Eventually.of_forall fun _ => le_max_right _ _) (hf.intervalIntegrable _ _))
  have hz : f 0 = 1 := by simp [f, P_zero hd]
  have he : f n = 0 := max_eq_right (sub_nonpos.mpr hp)
  rw [hz, he] at ht
  rw [A_eq, G, disc_sum hU zero_lt_one hp]
  simp only [Real.rpow_one]
  change X U - _ - _ ≤ (∑ j ∈ Finset.range n, f ((j : ℝ) + 1)) - _
  linarith only [hi, ht]

theorem disc_square (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    discrete U 2 1 ≤ 2 * h d * X U := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm := M_pos hU
  let n := ⌊M U⌋₊
  let f := fun t => (1 - predict U t) ^ 2
  have hf : Continuous f := (continuous_const.sub (P_cont hd U)).pow 2
  have hn : (n : ℝ) ≤ M U := Nat.floor_le hm.le
  have hp (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ M U) : predict U t ≤ 1 := by
    simpa only [P_M U hU] using P_mono hU ht hm.le ht'
  have hs : discrete U 2 1 = ∑ j ∈ Finset.range n, f ((j : ℝ) + 1) := by
    rw [discrete, ite_eq_right (by norm_num : (2 : ℝ) ≠ 0)]
    refine (tsum_eq_sum (s := Finset.range n) ?_).trans (Finset.sum_congr rfl ?_)
    · intro j hj
      have hl : (n : ℝ) ≤ j := by exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hj)
      have he : 1 ≤ predict U (j + 1) := by
        have hj' : M U ≤ j + 1 := (Nat.lt_floor_add_one _).le.trans (by change (n : ℝ) + 1 ≤ _; linarith)
        simpa only [P_M U hU] using P_mono hU hm.le (show (0 : ℝ) ≤ j + 1 by positivity) hj'
      rw [max_eq_right (sub_nonpos.mpr he), Real.zero_rpow (by norm_num)]
    · intro j hj
      have hl : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
      rw [max_eq_left (sub_nonneg.mpr (hp _ (by positivity) (hl.trans hn))), Real.rpow_two]
  have hi : discrete U 2 1 ≤ ∫ t in (0 : ℝ)..M U, f t := by
    rw [hs]
    refine le_trans ?_ (integral_mono_interval le_rfl (Nat.cast_nonneg n) hn
      (Filter.Eventually.of_forall fun t => sq_nonneg _) (hf.intervalIntegrable _ _))
    have he := sum_integral_adjacent_intervals (μ := volume) (a := fun j : ℕ => (j : ℝ))
      (n := n) (fun _ _ => hf.intervalIntegrable _ _)
    simp only [Nat.cast_zero, Nat.cast_succ] at he
    rw [← he]
    refine Finset.sum_le_sum fun j hj => ?_
    have hl : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    have hj' := integral_mono_on (μ := volume) (by linarith : (j : ℝ) ≤ j + 1)
      (intervalIntegrable_const (c := f (j + 1))) (hf.intervalIntegrable _ _) (by
        intro t ht
        have hle := P_mono hU ((Nat.cast_nonneg j).trans ht.1) (show (0 : ℝ) ≤ j + 1 by positivity) ht.2
        exact pow_le_pow_left₀ (sub_nonneg.mpr (hp _ (by positivity) (hl.trans hn)))
          (sub_le_sub_left hle 1) 2)
    simpa [intervalIntegral.integral_const] using hj'
  have h2 : (∫ t in (0 : ℝ)..M U, predict U t ^ 2) = M U / (4 / (d : ℝ) + 1) := by
    have he := integral_ratio_pow hm.le hm (show 0 < 4 / (d : ℝ) by positivity)
    rw [div_self hm.ne', Real.one_rpow, mul_one] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hm.le]
    intro t ht
    change ((t / M U) ^ (2 / (d : ℝ))) ^ 2 = _
    rw [← Real.rpow_mul_natCast (div_nonneg ht.1 hm.le), Nat.cast_ofNat,
      show 2 / (d : ℝ) * 2 = 4 / d by ring]
  refine hi.trans ?_
  have he : f = fun t => (1 - 2 * predict U t) + predict U t ^ 2 := by ext; unfold f; ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, P_integral hd hU hm.le, P_M U hU, h2]
  · simp only [smul_eq_mul, X, h]
    field_simp
    nlinarith
  all_goals apply Continuous.intervalIntegrable; have := P_cont hd U; fun_prop

end PowerRanks
end Drum
end
