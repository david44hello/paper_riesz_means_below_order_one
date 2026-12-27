-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksPack

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}


variable {σ E : ℝ}

theorem beta_real {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ s) =
    Real.Gamma a * Real.Gamma (1 + s) / Real.Gamma (a + (1 + s)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add a,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simp; positivity)]
  unfold Complex.betaIntegral
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
  simp [add_comm]


def cutoffRank (U : Set (Euc d)) (E : ℝ) := baseRank U * E ^ ((d : ℝ) / 2)

theorem cutoff_pos (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    0 < cutoffRank U E := mul_pos (base_pos hU) (Real.rpow_pos_of_pos hE _)

theorem pred_cutoff (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    predict U (cutoffRank U E) = E := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold cutoffRank
  change (baseRank U * E ^ ((d : ℝ) / 2) / baseRank U) ^ ((2 : ℝ) / d) = E
  rw [mul_div_cancel_left₀ _ (base_pos hU).ne', ← Real.rpow_mul hE.le,
    show (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 by field_simp, Real.rpow_one]

theorem discrete_zero (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    discrete U 0 E = ⌊cutoffRank U E⌋₊ := by
  have hcut := cutoff_pos hU hE
  have hset : {j : ℕ | 1 ≤ j ∧ predict U j ≤ E} =
      (Finset.Icc 1 ⌊cutoffRank U E⌋₊ : Finset ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc,
      Nat.le_floor_iff hcut.le]
    apply and_congr_right
    intro _
    conv_lhs => rw [← pred_cutoff hd hU hE]
    constructor
    · intro h
      exact le_of_not_gt (fun h' => (pred_strict hd hU hcut.le h').not_ge h)
    exact pred_le hU (by positivity)
  unfold discrete
  rw [ite_eq_left rfl, hset, Set.ncard_coe_finset, Nat.card_Icc]
  simp


/-- Left rectangles, including one at rank zero. -/
theorem rectangles {g : ℝ → ℝ} (hg : Continuous g)
    (ha : AntitoneOn g (Set.Ici 0)) (n : ℕ) :
    (∫ x in (0 : ℝ)..(n : ℝ), g x) ≤ ∑ k ∈ Finset.range n, g k := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
    (n := n) (fun _ _ => hg.intervalIntegrable _ _ (μ := volume))
  rw [Nat.cast_zero] at h
  rw [← h]
  apply Finset.sum_le_sum
  intro k _
  have hle : (k : ℝ) ≤ ↑(k + 1) := by exact_mod_cast Nat.le_succ k
  have hl := intervalIntegral.integral_mono_on hle (hg.intervalIntegrable _ _)
    (intervalIntegrable_const (c := g k) (μ := volume)) (fun y hy =>
      ha (Nat.cast_nonneg k) ((Nat.cast_nonneg k).trans hy.1) hy.1)
  simpa [intervalIntegral.integral_const] using hl

def summand (U : Set (Euc d)) (σ E x : ℝ) := max (E - predict U x) 0 ^ σ

theorem summand_cont (U : Set (Euc d)) (hσ : 0 ≤ σ) (E : ℝ) :
    Continuous (summand U σ E) := by
  unfold summand predict
  exact (Real.continuous_rpow_const hσ).comp
    (Continuous.max (continuous_const.sub
      ((Real.continuous_rpow_const (q := (2 : ℝ) / d)).comp
        (continuous_id.div_const _))) continuous_const)

theorem sum_lower (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ x in (0 : ℝ)..cutoffRank U E, summand U σ E x) ≤ discrete U σ E + E ^ σ := by
  let n := ⌊cutoffRank U E⌋₊
  have hcut := cutoff_pos hU hE
  have hn : cutoffRank U E ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hcont := summand_cont U hσ.le E
  have ha : AntitoneOn (summand U σ E) (Set.Ici 0) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (sub_le_sub_left (pred_le hU hx hxy) _) le_rfl) hσ.le
  apply (intervalIntegral.integral_mono_interval le_rfl hcut.le hn
    (Eventually.of_forall fun x => Real.rpow_nonneg (le_max_right _ _) _)
    (hcont.intervalIntegrable _ _)).trans
  apply (rectangles hcont ha (n + 1)).trans
  rw [Finset.sum_range_succ', discrete, ite_eq_right hσ.ne']
  have hz : summand U σ E 0 = E ^ σ := by
    unfold summand predict
    rw [zero_div, Real.zero_rpow (by positivity : (2 : ℝ) / d ≠ 0), sub_zero,
      max_eq_left hE.le]
  rw [Nat.cast_zero, hz]
  apply le_of_eq
  congr 1
  rw [tsum_eq_sum (s := Finset.range n)]
  · simp [summand]
  intro j hj
  have hj' : ((n + 1 : ℕ) : ℝ) ≤ j + 1 := by
    push_cast
    exact add_le_add_left (Nat.cast_le.mpr (le_of_not_gt (mt Finset.mem_range.mpr hj))) _
  have hs := pred_le hU hcut.le (hn.trans hj')
  rw [pred_cutoff hd hU hE] at hs
  rw [max_eq_right (sub_nonpos.mpr hs), Real.zero_rpow hσ.ne']


theorem pred_subst (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E)
    (hx : 0 ≤ x) :
    predict U (cutoffRank U E * x ^ ((d : ℝ) / 2)) = E * x := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold predict cutoffRank
  rw [show weylConst 0 d * vol U = baseRank U from rfl,
    mul_assoc, mul_div_cancel_left₀ _ (base_pos hU).ne',
    ← Real.mul_rpow hE.le hx, ← Real.rpow_mul (mul_nonneg hE.le hx),
    show (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 by field_simp, Real.rpow_one]

theorem beta_subst (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ x in (0 : ℝ)..cutoffRank U E, summand U σ E x) =
      cutoffRank U E * ((d : ℝ) / 2) * E ^ σ *
        (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (1 + σ) /
          Real.Gamma ((d : ℝ) / 2 + (1 + σ))) := by
  let a := (d : ℝ) / 2
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' : 0 < a := by linarith
  let f := fun u : ℝ => cutoffRank U E * u ^ a
  let df := fun u : ℝ => cutoffRank U E * (a * u ^ (a - 1))
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (df u) u := by
    intro u _
    exact (Real.hasDerivAt_rpow_const (.inr ha)).const_mul _
  have hcont : Continuous df :=
    continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr ha)))
  have h := intervalIntegral.integral_comp_mul_deriv hder hcont.continuousOn
    (summand_cont U hσ.le E)
  rw [show f 0 = 0 by simp [f, Real.zero_rpow ha'.ne'], show f 1 = cutoffRank U E by simp [f]] at h
  rw [← h, ← beta_real ha' hσ, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hn := sub_nonneg.mpr hu.2
  simp only [Function.comp_apply, f, df, a, summand, pred_subst hd hU hE hu.1]
  rw [show E - E * u = E * (1 - u) by ring,
    max_eq_left (mul_nonneg hE.le hn), Real.mul_rpow hE.le hn]
  ring


theorem riemann_proof : RiemannBound := by
  intro d hd U hU σ E hσ _ hE
  rcases hσ.eq_or_lt with rfl|hs
  · rw [discrete_zero hd hU hE, Real.rpow_zero, denom, add_zero,
      ← mul_assoc, mul_comm (vol U)]
    exact (Nat.lt_floor_add_one (cutoffRank U E)).le
  apply le_trans _ (sum_lower hd hU hs hE)
  rw [beta_subst hd hU hs hE]
  have hd' : (0 : ℝ) < d := by positivity
  have ha : 0 < (d : ℝ) / 2 := by positivity
  have hga := Real.Gamma_pos_of_pos ha
  unfold cutoffRank baseRank denom weylConst
  rw [add_zero, Real.Gamma_one, add_comm 1 ((d : ℝ) / 2),
    Real.Gamma_add_one ha.ne', add_comm ((d : ℝ) / 2) (1 + σ),
    Real.rpow_add hE]
  apply le_of_eq
  field_simp

end LocalRanks


end Drum
end
