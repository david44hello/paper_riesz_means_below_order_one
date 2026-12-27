-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Scale
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

def nu (d : ℕ) : ℝ := (d : ℝ) / 2
def index (U : Set (Euc d)) (E : ℝ) : ℝ := weylConst 0 d * vol U * E ^ nu d
def scale (d : ℕ) (E : ℝ) : ℝ := ((d : ℝ) + 2) / (12 * E)
def factor (d : ℕ) (σ E : ℝ) : ℝ := weylConst σ d * E ^ (nu d + σ)
def H (U : Set (Euc d)) (E : ℝ) : ℝ := factor d 1 E * vol U - riesz U 1 E
def beta (d : ℕ) : ℝ := (nu d + 1) / 8
def F (U : Set (Euc d)) (E : ℝ) : ℝ := Real.log (H U E) - beta d * Real.log E

/-- Volume comparison and the Gamma estimate of Section 7, at the Weyl prediction. -/
def PredictLoss : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {x : ℝ}, 1 ≤ x → 2 / 5 * x ^ (-(1 : ℝ) / d) * vol U ≤ loss U (scale d (predict U x))

theorem nu_one (hd : 2 ≤ d) : 1 ≤ nu d := by
  unfold nu
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem nu_pos (hd : 2 ≤ d) : 0 < nu d := lt_of_lt_of_le zero_lt_one (nu_one hd)

theorem p_pos (hU : IsFiniteVolOpen U) (hx : 0 < x) :
    0 < predict U x := by
  have := hU.vol_pos
  have := weylConst_pos (le_refl (0 : ℝ)) d
  unfold predict
  positivity

theorem p_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 0 ≤ x) (hxy : x ≤ y) :
    predict U x ≤ predict U y := by
  have h := mul_pos (weylConst_pos (le_refl (0 : ℝ)) d) hU.vol_pos
  exact Real.rpow_le_rpow (div_nonneg hx h.le) (div_le_div_of_nonneg_right hxy h.le)
    (by positivity)

theorem idx_pos (hU : IsFiniteVolOpen U) (hE : 0 < E) : 0 < index U E :=
  mul_pos (mul_pos (weylConst_pos le_rfl _) hU.vol_pos) (Real.rpow_pos_of_pos hE _)

theorem idx_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (ht : 0 ≤ t) (htE : t ≤ E) :
    index U t ≤ index U E :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htE (nu_pos hd).le)
    (mul_pos (weylConst_pos le_rfl _) hU.vol_pos).le

theorem idx_predict (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 0 ≤ x) :
    index U (predict U x) = x := by
  have h := mul_pos (weylConst_pos (le_refl (0 : ℝ)) d) hU.vol_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold index predict
  rw [← Real.rpow_mul (div_nonneg hx h.le), show 2 / (d : ℝ) * nu d = 1 by unfold nu; field_simp,
    Real.rpow_one, mul_div_cancel₀ _ h.ne']

theorem predict_idx (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 ≤ E) :
    predict U (index U E) = E := by
  have h := mul_pos (weylConst_pos (le_refl (0 : ℝ)) d) hU.vol_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold predict index
  rw [mul_div_cancel_left₀ _ h.ne', ← Real.rpow_mul hE,
    show nu d * (2 / (d : ℝ)) = 1 by unfold nu; field_simp, Real.rpow_one]

theorem scale_pos (d : ℕ) (hE : 0 < E) : 0 < scale d E := by unfold scale; positivity

theorem loss_anti (U : Set (Euc d)) (ht : 0 < t) (htE : t ≤ E) :
    loss U (scale d E) ≤ loss U (scale d t) := by
  apply loss_mono U (scale_pos d (ht.trans_le htE)).le
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left htE (by norm_num))

theorem fac_pos (d : ℕ) (hs : 0 ≤ σ) (hE : 0 < E) : 0 < factor d σ E :=
  mul_pos (weylConst_pos hs d) (Real.rpow_pos_of_pos hE _)

theorem wc_one (d : ℕ) : weylConst 1 d = weylConst 0 d / (nu d + 1) := by
  simpa only [nu, div_eq_mul_inv, mul_comm] using weyl_one d

theorem fac_one (hE : 0 < E) :
    factor d 1 E = weylConst 0 d * E ^ nu d * E / (nu d + 1) := by
  unfold factor
  rw [wc_one, Real.rpow_add hE, Real.rpow_one]
  ring

theorem freq_def (U : Set (Euc d)) (σ : ℝ) (hE : 0 < E) :
    freq U σ (Real.sqrt E) = vol U - riesz U σ E / factor d σ E := by
  unfold freq factor
  rw [Real.sq_sqrt hE.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hE.le,
    show (1 : ℝ) / 2 * (d + 2 * σ) = nu d + σ by unfold nu; ring]

theorem time_def (d : ℕ) (hE : 0 < E) :
    timeScale d 1 (Real.sqrt E) = scale d E := by
  simp [timeScale, scale, Real.sq_sqrt hE.le]

theorem heat_lower (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) : loss U (scale d E) ≤ freq U 1 (Real.sqrt E) := by
  rw [← time_def d hE]
  exact (heat (by omega : 1 ≤ d) hU (Real.sqrt_pos.mpr hE) le_rfl).1

theorem freq_pos (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) : 0 < freq U 1 (Real.sqrt E) :=
  (loss_pos_of_poincare hU (core_poincare (by omega : 1 ≤ d) hU) (scale_pos d hE)).trans_le
    (heat_lower heat hd hU hE)

theorem H_def (U : Set (Euc d)) (hE : 0 < E) :
    H U E = factor d 1 E * freq U 1 (Real.sqrt E) := by
  rw [freq_def U _ hE, mul_sub, mul_div_cancel₀ _ (fac_pos d zero_le_one hE).ne']
  rfl

theorem H_pos (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) : 0 < H U E := by
  rw [H_def U hE]
  exact mul_pos (fac_pos d zero_le_one hE) (freq_pos heat hd hU hE)

theorem U_ne (hU : IsFiniteVolOpen U) : U ≠ ∅ := by
  intro hu
  have hv := hU.2.1
  rw [hu, measure_empty] at hv
  exact lt_irrefl _ hv

theorem finite_count (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) :
    {j : ℕ | dirichletEig0 U j ≤ E}.Finite :=
  finite_spectrum (by omega : 1 ≤ d) hU E

theorem sum_at (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hs : 0 < σ) (ht : t ≤ E) :
    riesz U σ t = ∑ k ∈ (finite_count hd hU E).toFinset, (max (t - dirichletEig0 U k) 0) ^ σ := by
  rw [riesz, ite_eq_right hs.ne', rieszMean, ite_eq_right (U_ne hU)]
  refine tsum_eq_sum fun k hk => ?_
  have hk' : E < dirichletEig0 U k := by simpa using hk
  rw [max_eq_right (by linarith : t - dirichletEig0 U k ≤ 0), Real.zero_rpow hs.ne']

theorem riesz_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hs : 0 ≤ σ) (ht : t ≤ E) :
    riesz U σ t ≤ riesz U σ E := by
  rcases hs.eq_or_lt with heq|hpos
  · subst σ
    simp only [riesz, ite_true, dirichletCount, ite_eq_right (U_ne hU)]
    exact_mod_cast Set.ncard_le_ncard (fun j hj => le_trans hj ht) (finite_count hd hU E)
  rw [sum_at hd hU hpos ht, sum_at hd hU hpos (le_refl E)]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub ht le_rfl) le_rfl) hs

end Records
end Drum
end
