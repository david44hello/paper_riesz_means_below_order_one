-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksReferences

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

/-- The Faber–Krahn and Krahn–Szegő estimates used immediately before and
in [Sums], Lemma 5.4, for the first and second eigenvalues only. -/
def FirstTwo : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    (if d = 2 then Real.sqrt 2 else ((d : ℝ) / 2) ^ (2 / (d : ℝ))) * predict U k ≤
      dirichletEig U k

theorem firstRanks_of_two (hf : FirstTwo) : FirstRanks := by
  have hfk : FirstFK := by
    intro d hd U hU
    simpa using hf hd hU 1 le_rfl (by decide)
  intro d₀ hd₀ U₀ hU₀
  refine firstRanks_of_sums ?_ hfk hd₀ hU₀
  intro d hd U hU k hk hk'
  rcases hk.eq_or_lt with rfl | hl
  · have he : 1 ≤ if d = 2 then Real.sqrt 2 else ((d : ℝ) / 2) ^ (2 / (d : ℝ)) := by
      split
      · exact (Real.le_sqrt zero_le_one (by norm_num)).mpr (by norm_num)
      · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
        exact Real.one_le_rpow (by linarith) (by positivity)
    simpa using (le_mul_of_one_le_left (P_pos hU zero_lt_one).le he).trans (hfk hd hU)
  have he := hf hd hU 2 (by decide) le_rfl
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans ?_ (he.trans (show dirichletEig U 2 ≤ dirichletEig U k from
    dirichletEig0_mono (by omega) hU.1 (nonempty hU) (by omega : 2 - 1 ≤ k - 1)))
  refine le_trans (P_mono hU (Nat.cast_nonneg k) (Nat.cast_nonneg d)
    (Nat.cast_le.mpr hk')) ?_
  split
  · rename_i hd2
    subst d
    exact le_mul_of_one_le_left (P_pos hU (by positivity)).le
      ((Real.le_sqrt zero_le_one (by norm_num)).mpr (by norm_num))
  · change ((d : ℝ) / M U) ^ (2 / (d : ℝ)) ≤
      ((d : ℝ) / 2) ^ (2 / (d : ℝ)) * ((↑(2 : ℕ) : ℝ) / M U) ^ (2 / (d : ℝ))
    rw [← Real.mul_rpow (by positivity) (div_nonneg (by positivity) (M_pos hU).le), Nat.cast_ofNat,
      show (d : ℝ) / 2 * (2 / M U) = d / M U by ring]

private theorem blanchi_plane : 0.9 ≤ blanchiR 2 := by
  have h1 : unitBallVol 1 = 2 := by
    rw [ball_formula (by decide : 1 ≤ 1), Nat.cast_one, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, pow_one]
    field_simp
  have h2 : unitBallVol 2 = Real.pi := by
    rw [ball_formula (by decide : 1 ≤ 2), Real.sq_sqrt Real.pi_pos.le]
    norm_num [Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  apply le_of_sq_le_sq _ ((by norm_num : (0 : ℝ) ≤ 19 / 25).trans (blanchiR_lower (by decide)))
  rw [blanchiR, h2, show 2 - 1 = (1 : ℕ) by decide, h1, Nat.cast_ofNat, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
    show ((2 : ℝ) + 1) / 2 * 2 = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [Real.pi_gt_d2]

/-- A sufficient planar gain for the small ranks. There are two derivations,
one using the tabulated sums and one using the first two ranks and heat. -/
def PlaneGain : Prop :=
  ∀ {U : Set (Euc 2)}, IsFiniteVolOpen U → ∀ n : ℕ, 3 ≤ n → n ≤ 8 →
    0.52 * n * (n + 1 : ℝ) < M U * ∑ j ∈ Finset.range n, dirichletEig0 U j

theorem planeGain_of_table (ht : PlaneTable) : PlaneGain := by
  intro U hU n hn hn'
  have he := ht hU n hn hn'
  change _ < 4 * M U * _ at he
  have hu : (n : ℝ) ≤ 8 := by exact_mod_cast hn'
  nlinarith only [he, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]

private theorem plane_first_four (hb : BlanchiRanks) (hf : FirstTwo)
    {U : Set (Euc 2)} (hU : IsFiniteVolOpen U) (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 4) :
    0.52 * n * (n + 1 : ℝ) < M U * ∑ j ∈ Finset.range n, dirichletEig0 U j := by
  have hm := M_pos hU
  have he (k : ℕ) : predict U k = k / M U := by norm_num [predict, M]
  have h1 := hf (by decide) hU 1 le_rfl (by decide)
  have h2 := hf (by decide) hU 2 (by decide) le_rfl
  have h4 := hb (by decide) hU 4 (by decide)
  rw [he] at h1 h2 h4
  norm_num [dirichletEig] at h1 h2 h4
  field_simp at h1 h2 h4
  have h3 := mul_le_mul_of_nonneg_left
    (dirichletEig0_mono (by decide) hU.1 (nonempty hU) (by decide : 1 ≤ 2)) hm.le
  have hs : 1.4 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  interval_cases n <;> norm_num [Finset.sum_range_succ] <;>
    linarith only [h1, h2, h3, h4, hs, blanchi_plane]

private theorem plane_shifted (heat : HeatComparison) (iso : Cheeger)
    {U : Set (Euc 2)} (hU : IsFiniteVolOpen U) (n : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 8) :
    0.52 * n * (n + 1 : ℝ) < M U * ∑ j ∈ Finset.range n, dirichletEig0 U j := by
  let t := (n : ℝ) + 1
  let b := 1 / t + 0.04
  have ht : 0 < t := by unfold t; positivity
  have hB : b + coef 2 t * b ^ 2 ≤ 1 := by
    unfold b t; interval_cases n <;> norm_num [coef]
  have hc := (partial_le_riesz (by decide) hU (predict U t) n).trans
    (cutoff_heat heat iso (by decide) hU ht (by unfold b; positivity) hB)
  rw [show predict U t = t / M U by norm_num [predict, M],
      show h 2 = 1 / 2 by norm_num [h]] at hc
  have hm := M_pos hU
  unfold b at hc
  field_simp at hc
  unfold t at hc
  nlinarith only [hc, Nat.cast_nonneg (α := ℝ) n]

theorem planeGain_of_two (heat : HeatComparison) (iso : Cheeger)
    (hb : BlanchiRanks) (hf : FirstTwo) : PlaneGain := by
  intro U hU n hn hn'
  by_cases h4 : n ≤ 4
  · exact plane_first_four hb hf hU n hn h4
  exact plane_shifted heat iso hU n (by omega) hn'

end PowerRanks
end Drum
end
