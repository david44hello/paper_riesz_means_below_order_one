-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Layer
public import Drum.Proofs.HeatSeries
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false

/-!
## Corollary 3.3

We take positive integer orders tending to infinity and choose `k² = n / t`.
The Gamma quotient needed for the Weyl normalization follows from midpoint
log convexity and the Gamma recurrence, iterated once per spatial dimension.
-/

/-- The upper half-step estimate from log convexity of Gamma. -/
private theorem ht33_gamma_half_upper {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
  have hy : 0 < x + 1 := by positivity
  have hm : 0 < x + 1 / 2 := by positivity
  have hw : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr hy) hw hw (by norm_num)
  simp only [smul_eq_mul] at h
  change Real.log (Real.Gamma (1 / 2 * x + 1 / 2 * (x + 1))) ≤
    1 / 2 * Real.log (Real.Gamma x) +
      1 / 2 * Real.log (Real.Gamma (x + 1)) at h
  rw [show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring] at h
  have hlog :
      Real.log (Real.Gamma (x + 1 / 2)) + Real.log (Real.Gamma (x + 1 / 2)) ≤
        Real.log (Real.Gamma x) + Real.log (Real.Gamma (x + 1)) := by
    linarith only [h]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hm),
    Real.exp_log (Real.Gamma_pos_of_pos hx),
    Real.exp_log (Real.Gamma_pos_of_pos hy), Real.Gamma_add_one hx.ne'] at he
  calc
    Real.Gamma (x + 1 / 2) ^ 2 =
        Real.Gamma (x + 1 / 2) * Real.Gamma (x + 1 / 2) := sq _
    _ ≤ Real.Gamma x * (x * Real.Gamma x) := he
    _ = x * Real.Gamma x ^ 2 := by ring

/-- Shift the upper estimate back by one half and use the recurrence. -/
private theorem ht33_gamma_half_lower {x : ℝ} (hx : 0 < x - 1 / 2) :
    (x - 1 / 2) * Real.Gamma x ^ 2 ≤ Real.Gamma (x + 1 / 2) ^ 2 := by
  have h := ht33_gamma_half_upper hx
  rw [sub_add_cancel] at h
  calc
    (x - 1 / 2) * Real.Gamma x ^ 2 ≤
        (x - 1 / 2) * ((x - 1 / 2) * Real.Gamma (x - 1 / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h hx.le
    _ = Real.Gamma (x + 1 / 2) ^ 2 := by
      rw [show x + 1 / 2 = x - 1 / 2 + 1 by ring,
        Real.Gamma_add_one hx.ne']
      ring

/-- The quotient contributed by one additional spatial dimension. -/
private def ht33_gamma_step (a σ : ℝ) : ℝ :=
  Real.Gamma (1 + σ + a + 1 / 2) /
    (Real.Gamma (1 + σ + a) * Real.sqrt σ)

private theorem ht33_gamma_step_bounds {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    1 ≤ ht33_gamma_step a σ ∧ ht33_gamma_step a σ ≤ 1 + (1 + a) / σ := by
  let x := 1 + σ + a
  have hx : 0 < x := by
    dsimp only [x]
    positivity
  have hs : σ ≤ x - 1 / 2 := by
    dsimp only [x]
    linarith
  have hg := Real.Gamma_pos_of_pos hx
  have hd : 0 < Real.Gamma x ^ 2 * σ := mul_pos (pow_pos hg _) hσ
  have hp : 0 < ht33_gamma_step a σ := by
    change 0 < Real.Gamma (x + 1 / 2) / (Real.Gamma x * Real.sqrt σ)
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos hg (Real.sqrt_pos.mpr hσ))
  have hsq : ht33_gamma_step a σ ^ 2 =
      Real.Gamma (x + 1 / 2) ^ 2 / (Real.Gamma x ^ 2 * σ) := by
    unfold ht33_gamma_step
    rw [div_pow, mul_pow, Real.sq_sqrt hσ.le]
  have hlo : 1 ≤ ht33_gamma_step a σ ^ 2 := by
    rw [hsq, le_div_iff₀ hd, one_mul, mul_comm (Real.Gamma x ^ 2) σ]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.Gamma x))).trans
      (ht33_gamma_half_lower (x := x) (hσ.trans_le hs))
  have hhi : ht33_gamma_step a σ ^ 2 ≤ 1 + (1 + a) / σ := by
    rw [hsq, div_le_iff₀ hd]
    have hxs : (1 + (1 + a) / σ) * σ = x := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hσ.ne']
      dsimp only [x]
      ring
    calc
      Real.Gamma (x + 1 / 2) ^ 2 ≤ x * Real.Gamma x ^ 2 :=
        ht33_gamma_half_upper hx
      _ = (1 + (1 + a) / σ) * (Real.Gamma x ^ 2 * σ) := by
        rw [mul_comm (Real.Gamma x ^ 2) σ, ← mul_assoc, hxs]
  rw [sq] at hlo hhi
  have h1 : 1 ≤ ht33_gamma_step a σ := by
    apply le_of_not_gt
    intro h
    have hh := mul_lt_mul_of_pos_left h hp
    rw [mul_one] at hh
    exact (not_lt_of_ge hlo) (hh.trans h)
  exact ⟨h1, (le_mul_of_one_le_left hp.le h1).trans hhi⟩

private theorem ht33_const_div_tendsto (c : ℝ) :
    Tendsto (fun σ : ℝ => c / σ) atTop (𝓝 0) := by
  have hi : Tendsto (fun σ : ℝ => σ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul c

private theorem ht33_gamma_step_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (ht33_gamma_step a) atTop (𝓝 1) := by
  have hu : Tendsto (fun σ : ℝ => 1 + (1 + a) / σ) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (ht33_const_div_tendsto (1 + a))
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact (ht33_gamma_step_bounds ha hσ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact (ht33_gamma_step_bounds ha hσ).2

/-- Gamma quotient after removing the leading power of the order. -/
private def ht33_gamma_ratio (d : ℕ) (σ : ℝ) : ℝ :=
  Real.Gamma (1 + σ + (d : ℝ) / 2) /
    (Real.Gamma (1 + σ) * σ ^ ((d : ℝ) / 2))

private theorem ht33_gamma_ratio_succ (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ht33_gamma_ratio d.succ σ =
      ht33_gamma_ratio d σ * ht33_gamma_step ((d : ℝ) / 2) σ := by
  have hcancel (a b c p q : ℝ) (hb : b ≠ 0) :
      c / (a * (p * q)) = b / (a * p) * (c / (b * q)) := by
    rw [div_mul_div_comm,
      show a * p * (b * q) = b * (a * (p * q)) by ring,
      mul_div_mul_left _ _ hb]
  have hg : 0 < Real.Gamma (1 + σ + (d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  unfold ht33_gamma_ratio ht33_gamma_step
  rw [Nat.cast_succ, add_div, ← add_assoc (1 + σ) ((d : ℝ) / 2) (1 / 2),
    Real.rpow_add hσ, Real.sqrt_eq_rpow]
  exact hcancel _ _ _ _ _ hg.ne'

/-- The Gamma asymptotic required in the proof of Corollary 3.3. -/
private theorem ht33_gamma_ratio_tendsto (d : ℕ) :
    Tendsto (ht33_gamma_ratio d) atTop (𝓝 1) := by
  induction d with
  | zero =>
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hg := Real.Gamma_pos_of_pos (show 0 < 1 + σ by positivity)
    simp only [ht33_gamma_ratio, Nat.cast_zero, zero_div, add_zero,
      Real.rpow_zero, mul_one, div_self hg.ne']
  | succ d ih =>
    have h := ih.mul (ht33_gamma_step_tendsto (show 0 ≤ (d : ℝ) / 2 by positivity))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact (ht33_gamma_ratio_succ d hσ).symm

/-- Extract the limiting heat normalization from the Weyl constant. -/
private theorem ht33_weyl_scale (d : ℕ) {σ t k : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) (hk : 0 < k) (hk2 : k ^ 2 = σ / t) :
    (weylConst σ d * k ^ (d : ℝ))⁻¹ =
      (4 * Real.pi * t) ^ ((d : ℝ) / 2) * ht33_gamma_ratio d σ := by
  have hpow : k ^ (d : ℝ) = (σ / t) ^ ((d : ℝ) / 2) := by
    calc
      k ^ (d : ℝ) = k ^ ((2 : ℝ) * ((d : ℝ) / 2)) := by
        rw [show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring]
      _ = (σ / t) ^ ((d : ℝ) / 2) := by
        rw [Real.rpow_mul hk.le, Real.rpow_two, hk2]
  rw [hpow, Real.div_rpow hσ.le ht.le,
    Real.mul_rpow (show 0 ≤ 4 * Real.pi by positivity) ht.le]
  unfold weylConst ht33_gamma_ratio
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  <;> ring

/-- Positive-part scaling holds on both sides of the spectral cutoff. -/
private theorem ht33_positive_part {σ t k : ℝ} (ht : 0 < t) (hσ : 0 < σ)
    (hk2 : k ^ 2 = σ / t) (z : ℝ) :
    max (k ^ 2 - z) 0 = k ^ 2 * max (1 - t * z / σ) 0 := by
  have hz : k ^ 2 - z = k ^ 2 * (1 - t * z / σ) := by
    rw [hk2]
    field_simp
    <;> ring
  rw [hz]
  rcases le_total (1 - t * z / σ) 0 with h | h
  · rw [max_eq_right h, mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h)]
  · rw [max_eq_left h, max_eq_left (mul_nonneg (sq_nonneg k) h)]

/-- At integral order the rescaled Riesz series is precisely the series
appearing in the exponential approximation to the heat trace. -/
private theorem ht33_riesz_scale {d : ℕ} {U : Set (Euc d)} (hne : U ≠ ∅)
    {t k : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < (n : ℝ))
    (hk2 : k ^ 2 = (n : ℝ) / t) :
    riesz U (n : ℝ) (k ^ 2) = (k ^ 2) ^ (n : ℝ) *
      (∑' j, (max (1 - t * dirichletEig0 U j / (n : ℝ)) 0) ^ n) := by
  rw [riesz, if_neg hn.ne', rieszMean, if_neg hne, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Real.rpow_natCast]
  rw [ht33_positive_part ht hn hk2, mul_pow]

private theorem ht33_freq_scale {d : ℕ} {U : Set (Euc d)} (hne : U ≠ ∅)
    {t k : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < (n : ℝ))
    (hk : 0 < k) (hk2 : k ^ 2 = (n : ℝ) / t) :
    freq U (n : ℝ) k =
      vol U - ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * ht33_gamma_ratio d n) *
        (∑' j, (max (1 - t * dirichletEig0 U j / (n : ℝ)) 0) ^ n) := by
  have hpow : k ^ ((d : ℝ) + 2 * (n : ℝ)) =
      k ^ (d : ℝ) * (k ^ 2) ^ (n : ℝ) := by
    rw [Real.rpow_add hk, Real.rpow_mul hk.le, Real.rpow_two]
  have hp : 0 < (k ^ 2) ^ (n : ℝ) :=
    Real.rpow_pos_of_pos (sq_pos_of_pos hk) _
  have hcancel (A B C : ℝ) (hC : C ≠ 0) :
      C * A / (B * C) = B⁻¹ * A := by
    rw [mul_comm C, mul_div_mul_right _ _ hC, div_eq_inv_mul]
  rw [freq, ht33_riesz_scale hne ht hn hk2, hpow,
    ← mul_assoc (weylConst (n : ℝ) d), hcancel _ _ _ hp.ne',
    ht33_weyl_scale d ht hn hk hk2]

/-- The variational time parameter converges to `t / 6`. -/
private theorem ht33_time_tendsto (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun σ : ℝ => timeScale d σ (Real.sqrt (σ / t)))
      atTop (𝓝 (t / 6)) := by
  have h : Tendsto (fun σ : ℝ => ((d : ℝ) * t / 12) / σ + t / 6)
      atTop (𝓝 (0 + t / 6)) :=
    (ht33_const_div_tendsto ((d : ℝ) * t / 12)).add tendsto_const_nhds
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  dsimp only [timeScale]
  rw [Real.sq_sqrt (div_pos hσ ht).le]
  field_simp
  <;> ring

/-- Corollary 3.3. Bounded finite subsums of the heat trace follow from
the Riesz bound along the approximating cutoffs. -/
theorem heatTraceComparison_proof (hcmp : HeatComparison) :
    HeatTraceComparison := by
  intro d hd U hU t ht
  have hne : U ≠ ∅ := by
    intro hu
    have hvol := hU.2.1
    rw [hu, measure_empty] at hvol
    exact lt_irrefl _ hvol
  let k : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) / t)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have horder : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) :=
    hcast.eventually (eventually_ge_atTop (1 : ℝ))
  have hk : ∀ n : ℕ, 0 < (n : ℝ) → 0 < k n := by
    intro n hn
    exact Real.sqrt_pos.mpr (div_pos hn ht)
  have hk2 : ∀ n : ℕ, 0 < (n : ℝ) → k n ^ 2 = (n : ℝ) / t := by
    intro n hn
    exact Real.sq_sqrt (div_pos hn ht).le

  -- The Weyl normalization converges independently of the spectrum.
  have hratio : Tendsto (fun n : ℕ => ht33_gamma_ratio d (n : ℝ))
      atTop (𝓝 1) :=
    (ht33_gamma_ratio_tendsto d).comp hcast
  have hcoef : Tendsto
      (fun n : ℕ => (4 * Real.pi * t) ^ ((d : ℝ) / 2) *
        ht33_gamma_ratio d (n : ℝ))
      atTop (𝓝 ((4 * Real.pi * t) ^ ((d : ℝ) / 2))) := by
    simpa only [mul_one] using
      hratio.const_mul ((4 * Real.pi * t) ^ ((d : ℝ) / 2))

  -- Apply the series lemma to the actual zero-indexed Dirichlet spectrum.
  let B := (4 * Real.pi * t) ^ ((d:ℝ)/2)
  have hB : 0 < B := by unfold B; positivity
  let a (n j : ℕ) := (max (1 - t * dirichletEig0 U j / n) 0) ^ n
  have hsum : Summable (fun j => Real.exp (-t * dirichletEig0 U j)) := by
    apply summable_of_sum_le (c := vol U / B) (fun j => (Real.exp_pos _).le)
    intro S
    have hlim : Tendsto (fun n => ∑ j ∈ S, a n j) atTop
        (𝓝 (∑ j ∈ S, Real.exp (-t * dirichletEig0 U j))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      simpa only [a, neg_mul, neg_div, sub_eq_add_neg] using
        tendsto_max_pow (-t * dirichletEig0 U j)
    rw [le_div_iff₀ hB, mul_comm]
    apply le_of_tendsto (hcoef.mul hlim)
    filter_upwards [horder, hcoef.eventually (lt_mem_nhds hB)] with n hn hnB
    have hnp := zero_lt_one.trans_le hn
    have hs : Summable (a n) := by
      refine summable_of_ne_finset_zero (s := (finite_spectrum hd hU (n/t)).toFinset) ?_
      intro j hj
      have hgt : (n:ℝ)/t < dirichletEig0 U j := lt_of_not_ge fun h =>
        hj (Set.Finite.mem_toFinset _ |>.mpr h)
      have h : 1 ≤ t * dirichletEig0 U j / n := by
        rw [le_div_iff₀ hnp, one_mul, mul_comm]
        exact ((div_lt_iff₀ ht).mp hgt).le
      have hnz : n ≠ 0 := by exact_mod_cast hnp.ne'
      simp only [a, max_eq_right (sub_nonpos.mpr h), zero_pow hnz]
    have hle := (hcmp hd hU (hk n hnp) hn).1
    have hnn := (loss_nonneg U (timeScale_pos hd hnp.le (hk n hnp)).le).trans hle
    rw [ht33_freq_scale hne ht hnp (hk n hnp) (hk2 n hnp), sub_nonneg] at hnn
    exact (mul_le_mul_of_nonneg_left (hs.sum_le_tsum S
      (fun j _ => pow_nonneg (le_max_right _ _) n)) hnB.le).trans hnn
  have hseries := trace_limit (dirichletEig0 U) t ht
    (dirichletEig0_nonneg U) hsum
  have hfreq : Tendsto (fun n : ℕ => freq U (n : ℝ) (k n))
      atTop (𝓝 (traceLoss U t)) := by
    rw [traceLoss, heatTrace, if_neg hne]
    have hv : Tendsto (fun _ : ℕ => vol U) atTop (𝓝 (vol U)) :=
      tendsto_const_nhds
    refine (hv.sub (hcoef.mul hseries)).congr' ?_
    filter_upwards [horder] with n hn
    have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
    exact (ht33_freq_scale hne ht hn0 (hk n hn0) (hk2 n hn0)).symm

  -- Continuity of the variational infimum at the positive limiting time.
  have htime : Tendsto (fun n : ℕ => timeScale d (n : ℝ) (k n))
      atTop (𝓝 (t / 6)) :=
    (ht33_time_tendsto d ht).comp hcast
  have hloss : Tendsto (fun n : ℕ => loss U (timeScale d (n : ℝ) (k n)))
      atTop (𝓝 (loss U (t / 6))) :=
    (loss_continuous U (show 0 < t / 6 by positivity)).tendsto.comp htime

  -- The two finite-order inequalities hold simultaneously along this sequence.
  have hbounds : ∀ᶠ n : ℕ in atTop,
      loss U (timeScale d (n : ℝ) (k n)) ≤ freq U (n : ℝ) (k n) ∧
      freq U (n : ℝ) (k n) ≤ 7 * loss U (timeScale d (n : ℝ) (k n)) := by
    filter_upwards [horder] with n hn
    have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
    have hc := hcmp hd hU (hk n hn0) hn
    exact ⟨hc.1, hc.2.2⟩
  constructor
  · exact le_of_tendsto_of_tendsto hloss hfreq (hbounds.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto hfreq (hloss.const_mul 7)
      (hbounds.mono fun _ h => h.2)

end Drum
end
