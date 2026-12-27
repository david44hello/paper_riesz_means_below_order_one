-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsPersist
public import Drum.Proofs.RecordsBlocks

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

/-- The step from the first primitive at a record to the positive orders below one. -/
def RecordFractional : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
  ∀ {E : ℝ}, 0 < E → AtRecord U E → ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
    freq U 1 (Real.sqrt E) / 8 ≤ freq U σ (Real.sqrt E)

/-- Rounding estimate in the Weyl comparison at all large indices. -/
def Rounding : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
  ∀ {E : ℝ}, 0 < E → 2^24 ≤ index U E → ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 →
    factor d σ E * vol U * (1 - 8 * (index U E)^(-(7:ℝ)/8)) ≤ discrete U σ E

theorem high_order (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (hs : 1 ≤ σ) : freq U 1 (Real.sqrt E)/17 ≤ freq U σ (Real.sqrt E) := by
  have hk := Real.sqrt_pos.mpr hE
  have h1 := (heat (by omega : 1 ≤ d) hU hk (le_refl (1:ℝ))).2.2
  have h2 := (heat (by omega : 1 ≤ d) hU hk hs).1
  have ht : timeScale d 1 (Real.sqrt E) ≤ timeScale d σ (Real.sqrt E) := by
    unfold timeScale
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hm := loss_mono U (timeScale_pos (by omega : 1 ≤ d) zero_le_one hk).le ht
  linarith [freq_pos heat hd hU hE]

theorem strict_rounding (heat : HeatComparison) (pl : PredictLoss) (rounding : Rounding)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) (hi : 2^24 ≤ index U E)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hg : freq U 1 (Real.sqrt E) / 17 ≤ freq U σ (Real.sqrt E)) :
    riesz U σ E < discrete U σ E := by
  let x := index U E
  have hx : 1 ≤ x := by unfold x; linarith
  have hx0 := zero_lt_one.trans_le hx
  have hpl := pl hd hU hx
  rw [show predict U x = E from predict_idx hd hU hE.le] at hpl
  have hpow : 512 ≤ x ^ ((3:ℝ)/8) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hi (by norm_num : (0:ℝ) ≤ 3/8))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hcmp : 17 * (8 * x ^ (-(7:ℝ)/8)) < 2/5 * x ^ (-(1:ℝ)/d) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (neg_exp_le hd)) (by norm_num))
    have hh := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hx0 (-(7:ℝ)/8)).le
    rw [← Real.rpow_add hx0, show (3:ℝ)/8 + -7/8 = -1/2 by norm_num] at hh
    linarith [Real.rpow_pos_of_pos hx0 (-(7:ℝ)/8)]
  have hstrict : 8*x^(-(7:ℝ)/8)*vol U < freq U σ (Real.sqrt E) := by
    linarith [mul_lt_mul_of_pos_right hcmp hU.vol_pos,heat_lower heat hd hU hE]
  rw [freq_def U _ hE] at hstrict
  refine lt_of_lt_of_le ?_ (rounding hd hU hE hi hs hs')
  have hp := fac_pos d hs hE
  have hf := (div_lt_iff₀ hp).mp (lt_sub_comm.mp hstrict)
  change _ < factor d σ E * vol U * (1 - 8*x^(-(7:ℝ)/8))
  linarith

theorem record_gain (heat : HeatComparison) (disc : DiscreteComparison)
    (pl : PredictLoss) (frac : RecordFractional) (rounding : Rounding)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hN : 2^24 ≤ N)
    (hE : 0 < E) (hx : index U E ∈ Icc (9*N/8) (16*N)) (hr : AtRecord U E)
    {j : ℕ} (hj : (j:ℝ) ∈ Icc ((1-2*eta U N)*index U E) ((1-eta U N)*index U E)) :
    Gain U (eta U N) j := by
  have hn : 0 < N := by linarith
  have he := eta_lower pl hd hU (by linarith : 1 ≤ N)
  have hp : 0 < eta U N := lt_of_lt_of_le (by positivity) he
  have huv := eta_upper hU hn
  have hidx := idx_pos hU hE
  have hjn := (bounds hn hp.le huv hx).1.trans hj.1
  have hj1 : 1 < (j:ℝ) := by linarith
  have hj0 : 0 < (j:ℝ) := by linarith
  have hje : predict U (j*(1+eta U N)) ≤ E := by
    have hh : (j:ℝ)*(1+eta U N) ≤ index U E := by
      have hh' := mul_le_mul_of_nonneg_right hj.2 (by positivity : 0 ≤ 1+eta U N)
      nlinarith [mul_nonneg (sq_nonneg (eta U N)) hidx.le]
    exact (p_mono hd hU (by positivity) hh).trans_eq (predict_idx hd hU hE.le)
  constructor
  · refine hje.trans_lt ((dirichletCount_lt_iff_lt_eig (by omega : 1 ≤ d) hU
      (by exact_mod_cast hj1.le : 1 ≤ j)).mp ?_)
    have hz := record_zero heat hd hU hE hr
    have hlow : 8 * eta U N * vol U ≤ freq U 0 (Real.sqrt E) := by
      linarith [eta_loss heat hd hU hE hx.2]
    have hc := mul_le_mul_of_nonneg_left hlow (fac_pos d le_rfl hE).le
    rw [← zero_identity U hE] at hc
    have heq : factor d 0 E * (8*eta U N*vol U) = 8*eta U N*index U E := by
      rw [factor, index, add_zero]; ring
    rw [heq] at hc
    change 8*eta U N*index U E ≤ index U E - dirichletCount U E at hc
    have hlt : (dirichletCount U E:ℝ) < (j:ℝ) := by
      linarith [hj.1, mul_pos hp hidx]
    exact_mod_cast hlt
  · intro t ht σ hs
    have ht0 := (p_pos hU hj0).trans_le ht.1
    have hte := ht.2.trans hje
    have hit := idx_mono hd hU (p_pos hU hj0).le ht.1
    rw [idx_predict hd hU hj0.le] at hit
    have hi := hN.trans (hjn.trans hit)
    refine ⟨by have := freq_pos heat hd hU ht0; positivity, ?_⟩
    rcases le_total σ 1 with hs'|hs'
    · have hrec : freq U 1 (Real.sqrt E)/8 ≤ freq U σ (Real.sqrt E) := by
        rcases hs.eq_or_lt with h|h
        · subst σ; exact record_zero heat hd hU hE hr
        · exact frac hd hU hE hr h hs'
      have hg := persist heat hd hU ht0 hte hr hx.2 (hj.1.trans hit) hs hs' hrec
      exact ⟨hg, strict_rounding heat pl rounding hd hU ht0 hi hs hs' hg⟩
    · refine ⟨high_order heat hd hU ht0 hs',?_⟩
      have hp1 : predict U 1 < t := by
        by_contra! he'
        have := idx_mono hd hU ht0.le he'
        rw [idx_predict hd hU zero_le_one] at this
        linarith
      have hdisc := (disc hd hU (Real.sqrt_pos.mpr ht0) (by linarith : 19/20 ≤ σ)).2
      rw [Real.sq_sqrt ht0.le] at hdisc
      exact hdisc hp1

theorem assemble (heat : HeatComparison) (cb : StrictCountBound) (disc : DiscreteComparison)
    (pl : PredictLoss) (frac : RecordFractional) (rounding : Rounding) : RankBlocks := by
  intro d hd U hU N hN
  have hn : 0 < N := by linarith
  have hlow := eta_lower pl hd hU (by linarith : 1 ≤ N)
  have he := eta_upper hU hn
  refine ⟨hlow, level_blocks hn
    ((by positivity : 0 ≤ N ^ (-(1:ℝ)/d) / 640).trans hlow) he (eta_width hd hN hlow)
    _ (fun y => F U (predict U y)) (F U (predict U (16*N))) ?_⟩
  intro z hz
  obtain ⟨E,hE,hx,hr,rfl⟩ := record_levels heat hd hU hn hz
  refine ⟨index U E,hx,?_,fun j hj => record_gain heat disc pl frac rounding hd hU hN hE hx hr hj⟩
  intro y hy
  have hy0 := hn.trans_le hy.1
  have ht := p_pos hU hy0
  have htE := (p_mono hd hU hy0.le hy.2).trans_eq (predict_idx hd hU hE.le)
  have hi := idx_predict hd hU hy0.le
  have h := F_growth heat cb hd hU ht htE hn (hy.1.trans_eq hi.symm)
  rw [hi] at h
  exact ⟨hr.1 _ ht htE, h⟩

end Records
end Drum
end
