-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksBase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

private theorem grad_int {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    Integrable (gradSq v) := by
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i v) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hv.1.continuous_fderiv (by simp))
  apply (hc.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport (pd i v)) from hv.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1))
  intro x hx
  apply subset_tsupport
  exact fun he => hx (by change pd i v x ^ 2 = 0; rw [he]; norm_num)

private theorem test_square {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    (fun x => 2 * v x - v x * v x) ∈ testFunctions U := by
  exact ⟨(contDiff_const.mul hv.1).sub (hv.1.mul hv.1),
    (hv.2.1.smul_left (f := fun _ => (2 : ℝ))).sub (hv.2.1.smul_left (f := v)),
    (tsupport_sub _ _).trans (union_subset
      ((tsupport_mul_subset_right).trans hv.2.2)
      ((tsupport_mul_subset_left).trans hv.2.2))⟩

private theorem grad_square {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (x : Euc d) :
    gradSq (fun x => 2 * v x - v x * v x) x = (2 * (1 - v x)) ^ 2 * gradSq v x := by
  have hv' := (hv.1.differentiable (by simp) x).hasFDerivAt
  unfold gradSq pd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (fderiv ℝ ((fun y => 2 * v y) - v * v) x) _ ^ 2 = _
  rw [((hv'.const_mul 2).sub (hv'.mul hv')).fderiv]
  simp [smul_eq_mul]
  ring


private theorem young {c s b g z : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) (hb : b ≤ 1)
    (hc : c ^ 2 ≤ (1 - b) * s) :
    c * Real.sqrt ((2 * z) ^ 2 * g) ≤ (1 - b) * z ^ 2 + s * g := by
  have hn := sub_nonneg.mpr hb
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg ((1 - b) * z ^ 2 - s * g),
    mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg z) hg)]

/-- The non-strict form of (ds:volume), with a quadratic certificate for any
desired lower bound b. It suffices for both Sections 7 and 9. -/
theorem volume_bound (iso : Cheeger) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : (b * (volRadius U / d)) ^ 2 ≤ (1 - b) * s) :
    b * vol U ≤ loss U s := by
  apply le_loss
  intro v hv
  let f := fun x => 2 * v x - v x * v x
  have hf : f ∈ testFunctions U := test_square hv
  have fi : IntegrableOn f U := (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).integrableOn
  have ci : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const (hs := hU.2.2.ne)
  have ri : IntegrableOn (fun x => (1 - v x) ^ 2) U := by
    convert ci.sub fi using 1
    ext x; simp [f]; ring
  have gi := grad_int hv
  have gn : ∀ x, 0 ≤ gradSq v x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∫ x in U, f x) = vol U - ∫ x in U, (1 - v x) ^ 2 := by
    rw [show vol U = ∫ _x in U, (1 : ℝ) by simp [vol, Measure.real], ← integral_sub ci ri]
    congr 1; ext x; dsimp [f]; ring
  have hh := mul_le_mul_of_nonneg_left (iso hd hU f hf) hb
  rw [he, ← mul_assoc] at hh
  have hi : b * (volRadius U / d) * (∫ x in U, Real.sqrt (gradSq f x)) ≤
      (1 - b) * (∫ x in U, (1 - v x) ^ 2) + s * (∫ x in U, gradSq v x) := by
    by_cases ht : IntegrableOn (fun x => Real.sqrt (gradSq f x)) U
    · rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (ri.const_mul _) (gi.integrableOn.const_mul _)]
      apply integral_mono (ht.const_mul _) ((ri.const_mul _).add (gi.integrableOn.const_mul _))
      intro x
      simp only [Pi.add_apply, f, grad_square hv]
      exact young hs.le (gn x) hb' hc
    · rw [integral_undef ht, mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb') (integral_nonneg fun _ => sq_nonneg _))
        (mul_nonneg hs.le (integral_nonneg gn))
  have hg := mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := U) gi (Filter.Eventually.of_forall gn)) hs.le
  unfold cost energy
  linarith only [hh, hi, hg]


private theorem gamma_step {ν : ℝ} (hν : 1 ≤ ν)
    (hΓ : Real.Gamma (ν + 1) ≤ ((ν + 1) / 2) ^ ν) :
    Real.Gamma (ν + 1 + 1) ≤ ((ν + 1 + 1) / 2) ^ (ν + 1) := by
  have hv : 0 < ν := by linarith
  have h2 : (2 : ℝ) ≤ (1 + 1 / (ν + 1)) ^ (ν + 1) := by
    convert one_add_mul_self_le_rpow_one_add
      (show -1 ≤ 1 / (ν + 1) by linarith [show 0 < 1 / (ν + 1) by positivity])
      (show 1 ≤ ν + 1 by linarith) using 1
    field_simp
    ring
  rw [Real.Gamma_add_one (by positivity : ν + 1 ≠ 0)]
  calc
    _ ≤ (ν + 1) * ((ν + 1) / 2) ^ ν := mul_le_mul_of_nonneg_left hΓ (by positivity)
    _ = 2 * ((ν + 1) / 2) ^ (ν + 1) := by rw [Real.rpow_add_one (by positivity)]; ring
    _ ≤ (1 + 1 / (ν + 1)) ^ (ν + 1) * ((ν + 1) / 2) ^ (ν + 1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp

theorem gamma_le (hd : 2 ≤ d) :
    Real.Gamma ((d : ℝ) / 2 + 1) ≤ (((d : ℝ) / 2 + 1) / 2) ^ ((d : ℝ) / 2) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases hd.eq_or_lt with he | he
    · subst d; norm_num [Real.Gamma_add_one, Real.Gamma_one]
    rcases (show 3 ≤ d by omega).eq_or_lt with he | he
    · subst d
      push_cast
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0),
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_mul_natCast (by positivity)]
      rw [show ((1 : ℝ) / 2 + 1) * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [Real.pi_lt_d2]
    have hc : (d : ℝ) / 2 = ((d - 2 : ℕ) : ℝ) / 2 + 1 := by
      rw [Nat.cast_sub hd]; push_cast; ring
    rw [hc]
    exact gamma_step (by have : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d - 2 by omega)
                         linarith) (ih (d - 2) (by omega) (by omega))


private theorem ball_weyl (hd : 2 ≤ d) :
    1 ≤ unitBallVol d * weylConst 0 d * (((d : ℝ) + 2) / 2) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hg := gamma_le hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpi : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 * Real.sqrt Real.pi) ^ d := by
    rw [← Real.rpow_natCast, show (d : ℝ) / 2 = 1 / 2 * (d : ℝ) by ring,
      Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    norm_num
  unfold unitBallVol weylConst
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), hpi, add_zero, Real.Gamma_one, add_comm (1 : ℝ)]
  have hg2 := pow_le_pow_left₀ (by positivity) hg 2
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show (d : ℝ) / 2 * 2 = d by ring, Real.rpow_natCast] at hg2
  rw [mul_pow]
  field_simp
  have he : (((d : ℝ) + 2) / 2) ^ d = 2 ^ d * (((d : ℝ) / 2 + 1) / 2) ^ d := by
    rw [← mul_pow]; congr 1; ring
  rw [show (d : ℝ) / 2 + 1 = (d + 2) / 2 by ring] at hg2 he
  nlinarith only [he, mul_le_mul_of_nonneg_left hg2 (show (0 : ℝ) ≤ 2 ^ d by positivity)]

theorem radius_predict (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {t : ℝ} (ht : 0 < t) :
    volRadius U ^ 2 * predict U t ≤ (((d : ℝ) + 2) / 2) ^ 2 * t ^ (2 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hw := weylConst_pos (by norm_num : (0 : ℝ) ≤ 0) d
  have hv := hU.vol_pos
  have hb := ball_weyl hd
  have hu : 0 < unitBallVol d := by
    by_contra! hh
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hh hw.le)
      (show 0 ≤ (((d : ℝ) + 2) / 2) ^ d by positivity)
    linarith
  have he : (((d : ℝ) + 2) / 2) ^ 2 =
      ((((d : ℝ) + 2) / 2) ^ d) ^ (2 / (d : ℝ)) := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ hd'.ne', Real.rpow_two]
  unfold volRadius predict
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show 1 / (d : ℝ) * 2 = 2 / (d : ℝ) by ring, he,
    ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) ht.le]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  field_simp
  nlinarith only [hb]


/-- Volume-scale lower bound at an arbitrary real rank. One can verify
`b + coef d t * b^2 ≤ 1` without manipulating the explicit square root B(t). -/
theorem volume_predict_bound (iso : Cheeger) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hc : b + coef d t * b ^ 2 ≤ 1) :
    b * vol U ≤ loss U (((d : ℝ) + 2) / (12 * predict U t)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp := P_pos hU ht
  have hbc : b ≤ 1 := by
    have : 0 ≤ coef d t := by unfold coef; positivity
    exact (le_add_of_nonneg_right (mul_nonneg this (sq_nonneg b))).trans hc
  apply volume_bound iso hd hU (by positivity) hb hbc
  have hc' : coef d t * b ^ 2 ≤ 1 - b := by linarith only [hc]
  unfold coef at hc'
  field_simp at hc' ⊢
  nlinarith only [mul_le_mul_of_nonneg_left (radius_predict hd hU ht) (sq_nonneg b),
    mul_le_mul_of_nonneg_right hc' (show 0 ≤ (d : ℝ) + 2 by positivity)]

theorem A_lower (hc : HeatComparison) (iso : Cheeger) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {b : ℝ} (hb : 0 ≤ b) (hB : b + coef d (M U) * b ^ 2 ≤ 1) :
    X U * b ≤ A U := by
  have hv := volume_predict_bound iso hd hU (M_pos hU) hb hB
  rw [P_M U hU] at hv
  have hf := (hc (by omega : 1 ≤ d) hU zero_lt_one (le_refl 1)).1
  simp only [timeScale, one_pow, mul_one] at hv hf
  rw [X_eq, A, mul_assoc, mul_comm (vol U)]
  exact mul_le_mul_of_nonneg_left (hv.trans hf) (weylConst_pos zero_le_one d).le

end PowerRanks
end Drum
end
