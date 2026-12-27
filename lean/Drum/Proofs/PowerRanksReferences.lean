-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksCutoff

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

/-! Optional adapters from positive-rank and area-normalized versions of
the cited external estimates to the weaker forms actually used in Section 7. -/

/-- Table entries in [Sums], proof of Lemma 5.5, p. 14. -/
def planeEntry : ℕ → ℝ
  | 3 => 29.2
  | 4 => 47.0
  | 5 => 68.4
  | 6 => 93.6
  | 7 => 122.2
  | 8 => 154.5
  | _ => 0

/-- Only area π is needed. -/
def UnitPlaneTable : Prop :=
  ∀ {U : Set (Euc 2)}, IsFiniteVolOpen U → vol U = Real.pi →
    ∀ n : ℕ, 3 ≤ n → n ≤ 8 → planeEntry n ≤ ∑ j ∈ Finset.range n, dirichletEig0 U j

theorem planeTable_of_unit (table : UnitPlaneTable) : PlaneTable := by
  intro U hU n hn hn'
  have hv := hU.vol_pos
  let r := Real.sqrt (Real.pi / vol U)
  have hr : 0 < r := by unfold r; positivity
  have he : r ^ 2 = Real.pi / vol U := Real.sq_sqrt (by positivity)
  have hv' : vol (dilateSet r U) = Real.pi := by
    rw [vol_dilateSet hr, he, div_mul_cancel₀ _ hv.ne']
  have ht := table (dilate_open hU hr) hv' n hn hn'
  simp_rw [dirichletEig0_dilateSet hr, zpow_neg, zpow_two, ← sq, he, inv_div, ← Finset.mul_sum] at ht
  have hw : 4 * (weylConst 0 2 * vol U) = vol U / Real.pi := by
    unfold weylConst
    norm_num [Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    ring
  rw [hw]
  refine lt_of_lt_of_le ?_ ht
  interval_cases n <;> norm_num [planeEntry]

/-- [Sums], Lemma 5.4, using one-based ranks. -/
def FirstD : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ k : ℕ, 1 ≤ k → k ≤ d → predict U k ≤ dirichletEig U k

/-- Faber–Krahn with the numerical estimates from the proof of Lemma 5.4.
The d = 2 estimate has been weakened to a non-strict inequality. -/
def FirstFK : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    (if d = 2 then Real.sqrt 2 else ((d : ℝ) / 2) ^ (2 / (d : ℝ))) * predict U 1 ≤
      dirichletEig U 1

theorem firstRanks_of_sums (hf : FirstD) (hfk : FirstFK) : FirstRanks := by
  intro d hd U hU
  constructor
  · have ht : 1 < (if d = 2 then Real.sqrt 2 else ((d : ℝ) / 2) ^ (2 / (d : ℝ))) := by
      split
      · exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      · have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
        exact Real.one_lt_rpow (by linarith) (by positivity)
    exact (lt_mul_of_one_lt_left (P_pos hU zero_lt_one) ht).trans_le (hfk hd hU)
  · intro j hj
    simpa [dirichletEig] using hf hd hU (j + 1) (by omega) hj

/-- Coefficient in [Blanchi], Theorem 1. -/
def blanchiR (d : ℕ) : ℝ :=
  ((d : ℝ) + 1) * unitBallVol d / (2 * Real.sqrt d * unitBallVol (d - 1)) *
    ((d : ℝ) / (d + 1)) ^ (((d : ℝ) + 1) / 2)

/-- Rank form of [Blanchi], Theorem 1, using positive integer ranks. -/
def BlanchiRanks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ k : ℕ, 1 ≤ k → blanchiR d ^ (2 / (d : ℝ)) * predict U k ≤ dirichletEig U k

theorem ball_formula (hd : 1 ≤ d) :
    unitBallVol d = Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [unitBallVol, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem ball_ratio (hd : 2 ≤ d) :
    unitBallVol d / unitBallVol (d - 1) =
      Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have hd' : 1 ≤ d := by omega
  have h := pow_succ (Real.sqrt Real.pi) (d - 1)
  rw [Nat.sub_add_cancel hd'] at h
  rw [ball_formula hd', ball_formula (show 1 ≤ d - 1 by omega), Nat.cast_sub hd', Nat.cast_one,
    show ((d : ℝ) - 1) / 2 + 1 = (d + 1) / 2 by ring, h]
  field_simp

private theorem gamma_ratio_sq {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1/2) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
  have hg := Real.convexOn_log_Gamma.2 (show x ∈ Ioi (0 : ℝ) from hx)
    (show x + 1 ∈ Ioi (0 : ℝ) from by simp; positivity)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Function.comp_apply] at hg
  rw [show 1/2 * x + 1/2 * (x + 1) = x + 1/2 by ring, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hg
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hx.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith

private theorem elementary_ratio {x : ℝ} (hx : 0 < x) :
    (19 / 25 : ℝ) ^ 2 ≤ Real.pi / 2 * (x / (x + 1)) ^ x := by
  have he : (Real.exp 1)⁻¹ ≤ (x / (x + 1)) ^ x := by
    rw [← Real.exp_neg, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
    have hl := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    rw [Real.log_div (by positivity) hx.ne'] at hl
    rw [Real.log_div hx.ne' (by positivity)]
    field_simp at hl
    linarith only [hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  have hπ := Real.pi_gt_d4
  have hE := Real.exp_one_lt_d9
  field_simp
  linarith

private theorem blanchi_sq (hd : 2 ≤ d) :
    Real.pi / 2 * ((d : ℝ) / (d + 1)) ^ (d : ℝ) ≤ blanchiR d ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := gamma_ratio_sq (show 0 < ((d : ℝ) + 1) / 2 by positivity)
  rw [show ((d : ℝ) + 1) / 2 + 1 / 2 = d / 2 + 1 by ring] at he
  have hq : 0 < (d : ℝ) / (d + 1) := by positivity
  rw [blanchiR, show ((d : ℝ) + 1) * unitBallVol d / (2 * Real.sqrt d * unitBallVol (d - 1)) =
      ((d : ℝ) + 1) / (2 * Real.sqrt d) * (unitBallVol d / unitBallVol (d - 1)) by ring,
    ball_ratio hd, mul_pow, ← Real.rpow_mul_natCast hq.le, Nat.cast_ofNat,
    show ((d : ℝ) + 1) / 2 * 2 = d + 1 by ring, Real.rpow_add_one hq.ne',
    mul_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hd'.le, Real.sq_sqrt Real.pi_pos.le]
  field_simp
  rw [show (d : ℝ) / 2 + 1 = (d + 2) / 2 by ring] at he
  linarith only [he]

theorem blanchiR_lower (hd : 2 ≤ d) : 19 / 25 ≤ blanchiR d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply le_of_sq_le_sq ((elementary_ratio hd').trans (blanchi_sq hd))
  rw [blanchiR, ball_formula (show 1 ≤ d by omega), ball_formula (show 1 ≤ d - 1 by omega)]
  positivity

/-- The last counted rank (including a possible equality) suffices. -/
theorem blanchi_of_ranks (hr : BlanchiRanks) : Blanchi := by
  intro d hd U hU E hE
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm := M_pos hU
  let n := dirichletCount U E
  change (n : ℝ) ≤ 25 / 19 * M U * E ^ ((d : ℝ) / 2)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Nat.cast_zero]; positivity
  have he := (hr hd hU n hn).trans ((le_dirichletCount_iff_eig_le
    (by omega) hU (E := E) hn).mp le_rfl)
  have hR := blanchiR_lower hd
  have hR0 : 0 ≤ blanchiR d := by linarith
  have h := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hR0 _)
    (P_pos hU (by positivity)).le) he (show 0 ≤ (d : ℝ) / 2 by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hR0 _) (P_pos hU (by positivity)).le,
    P_inv hd hU (Nat.cast_nonneg n), ← Real.rpow_mul hR0,
    show 2 / (d : ℝ) * (d / 2) = 1 by field_simp, Real.rpow_one] at h
  have hb := (mul_le_mul_of_nonneg_right hR (div_nonneg (Nat.cast_nonneg n) hm.le)).trans h
  field_simp at hb
  linarith only [hb]

end PowerRanks
end Drum
end
