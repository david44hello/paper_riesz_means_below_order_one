-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Scale
public import Drum.Proofs.Obstacle
public import Drum.Proofs.RecordsCalculus

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {Y : Set (Euc d)} {t : ℝ}

/-!
The count estimates used in the upper bounds of Proposition A5.1.

The three hypotheses below are our Theorem 3.2, Lemma 5.1 and
Theorem 8.1, respectively. The variational inequalities and the
conversion between frequency and energy are proved in the imported
files. No further spectral or geometric assumptions are needed here.
-/

/-- The order-zero Riesz sum uses the inclusive count. -/
private theorem a51ocCountGap (Y : Set (Euc d)) (t : ℝ) :
    weylConst 0 d * t ^ ((d : ℝ) / 2) * vol Y - riesz Y 0 t =
      countGap Y t := by
  rw [countGap, riesz, if_pos rfl, mul_right_comm (weylConst 0 d)]

/-- The factor relating the two Weyl normalizations is independent
of the energy. The remaining factor is exactly the reciprocal of t. -/
private theorem a51ocOne (Y : Set (Euc d)) (ht : 0 < t) :
    weylConst 0 d * t ^ ((d : ℝ) / 2) * vol Y -
        weylConst 0 d / weylConst 1 d * riesz Y 1 t / t =
      weylConst 0 d * t ^ ((d : ℝ) / 2) * deficit Y 1 t := by
  have hw : 0 < weylConst 1 d := weylConst_pos zero_le_one d
  have hp : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have he :
      weylConst 0 d * t ^ ((d : ℝ) / 2) *
          (riesz Y 1 t / (weylConst 1 d * (t ^ ((d : ℝ) / 2) * t))) =
        weylConst 0 d / weylConst 1 d * riesz Y 1 t / t := by
    field_simp <;> ring
  rw [deficit, Real.rpow_add ht, Real.rpow_one, mul_sub, he]

/-- The lower comparison in Theorem 3.2 controls the variational
loss at the first-mean scale in the normalization needed for A5.1. -/
private theorem a51ocLoss (hh : HeatComparison) (hd : 1 ≤ d)
    (hY : IsFiniteVolOpen Y) (ht : 0 < t) :
    weylConst 0 d * t ^ ((d : ℝ) / 2) * loss Y (timeScale d 1 (Real.sqrt t)) ≤
      weylConst 0 d * t ^ ((d : ℝ) / 2) * vol Y -
        weylConst 0 d / weylConst 1 d * riesz Y 1 t / t := by
  have hk := Real.sqrt_pos.mpr ht
  have hp : 0 ≤ weylConst 0 d * t ^ ((d : ℝ) / 2) :=
    mul_nonneg (weylConst_pos le_rfl d).le (Real.rpow_nonneg ht.le _)
  rw [a51ocOne Y ht, deficit_sqrt Y 1 ht]
  exact mul_le_mul_of_nonneg_left (hh hd hY hk (le_refl 1)).1 hp

/-- The count deficit is bounded above by 32 times the normalized
first-mean deficit, including at energies equal to eigenvalues. -/
private theorem a51ocMiddle (hh : HeatComparison) (hs : StrictCountBound)
    (hd : 2 ≤ d) (hY : IsFiniteVolOpen Y) (ht : 0 < t) :
    weylConst 0 d * t ^ ((d : ℝ) / 2) * vol Y - riesz Y 0 t ≤
      32 * (weylConst 0 d * t ^ ((d : ℝ) / 2) * vol Y -
        weylConst 0 d / weylConst 1 d * riesz Y 1 t / t) := by
  have h₀ := Records.count_upper hs hd hY ht
  have h₁ := a51ocLoss hh (by omega : 1 ≤ d) hY ht
  rw [a51ocCountGap]
  rw [Records.time_def d ht] at h₁
  unfold Records.nu at h₀
  exact h₀.trans ((by ring : 32 * weylConst 0 d * t ^ ((d : ℝ) / 2) * loss Y (Records.scale d t) =
    32 * (weylConst 0 d * t ^ ((d : ℝ) / 2) * loss Y (Records.scale d t))).le.trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)))

/-- The upper comparison in Theorem 3.2 with comparison time one.
We also retain nonnegativity from the lower comparison. -/
private theorem a51ocHeat (hh : HeatComparison) (hd : 1 ≤ d)
    (hY : IsFiniteVolOpen Y) {k : ℝ} (hk : 0 < k) :
    0 ≤ freq Y 1 k ∧
      freq Y 1 k ≤ (1 + 6 * timeScale d 1 k) * loss Y 1 := by
  obtain ⟨hl, hu, _⟩ := hh hd hY hk (le_refl 1)
  have hp : 0 < timeScale d 1 k := timeScale_pos hd zero_le_one hk
  refine ⟨(loss_nonneg Y hp.le).trans hl, ?_⟩
  simpa only [div_one] using hu 1 zero_lt_one

/-- At energies at most one, the Weyl power absorbs the reciprocal
energy in the heat comparison, also in the endpoint dimension two. -/
private theorem a51ocPower (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1) :
    t ^ ((d : ℝ) / 2) ≤ t := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 ≤ (d : ℝ) / 2 - 1 := by linarith
  have hp : t ^ ((d : ℝ) / 2 - 1) ≤ 1 :=
    Real.rpow_le_one ht.le ht' he
  calc
    _ = t ^ ((d : ℝ) / 2 - 1) * t := by
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    _ ≤ t := mul_le_of_le_one_left ht.le hp

private theorem a51ocTime (d : ℕ) (ht : 0 < t) :
    timeScale d 1 (Real.sqrt t) = timeScale d 1 1 / t := by
  simp only [timeScale, Real.sq_sqrt ht.le, one_pow, mul_one]
  field_simp <;> ring

/-- Uniform first-mean estimate in units of the loss at time one. -/
private theorem a51ocFirstUpper (hh : HeatComparison) (hd : 2 ≤ d)
    (hY : IsFiniteVolOpen Y) (ht : 0 < t) (ht' : t ≤ 1) :
    t ^ ((d : ℝ) / 2) * deficit Y 1 t ≤
      (1 + 6 * timeScale d 1 1) * loss Y 1 := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨hf, hu⟩ := a51ocHeat hh hd' hY (Real.sqrt_pos.mpr ht)
  have hD := loss_nonneg Y zero_le_one
  have hp := a51ocPower hd ht ht'
  rw [a51ocTime d ht] at hu
  rw [deficit_sqrt Y 1 ht]
  calc
    _ ≤ t * freq Y 1 (Real.sqrt t) :=
      mul_le_mul_of_nonneg_right hp hf
    _ ≤ t * ((1 + 6 * (timeScale d 1 1 / t)) * loss Y 1) :=
      mul_le_mul_of_nonneg_left hu ht.le
    _ = (t + 6 * timeScale d 1 1) * loss Y 1 := by
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add ht' le_rfl) hD

/-- Lemma 5.1 supplies the other sign of the count error. Its
energy power is at most one, and the frequency on its right hand
side is already the unit frequency. -/
private theorem a51ocCountLower (hh : HeatComparison) (hc : CountError)
    (hd : 2 ≤ d) (hY : IsFiniteVolOpen Y) (ht : 0 < t) (ht' : t ≤ 1) :
    -(58 * (weylConst 0 d * (1 + 6 * timeScale d 1 1))) * loss Y 1 ≤
      countGap Y t := by
  have hd' : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hf, hu⟩ := a51ocHeat hh hd' hY (k := 1) zero_lt_one
  have hw : 0 ≤ weylConst 0 d := (weylConst_pos le_rfl d).le
  have hC : 0 ≤ countConstant d := by
    unfold countConstant
    positivity
  have hp : t ^ (((d : ℝ) - 1) / 2) ≤ 1 :=
    Real.rpow_le_one ht.le ht' (by linarith)
  have hb :
      countConstant d * weylConst 0 d * t ^ (((d : ℝ) - 1) / 2) * freq Y 1 1 ≤
        58 * (weylConst 0 d * (1 + 6 * timeScale d 1 1)) * loss Y 1 := by
    calc
      _ ≤ countConstant d * weylConst 0 d * freq Y 1 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg hC hw) hp) hf
      _ ≤ 58 * weylConst 0 d * ((1 + 6 * timeScale d 1 1) * loss Y 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hc hd).1.le hw) hu hf
          (mul_nonneg (by norm_num) hw)
      _ = _ := by ring
  refine le_trans ?_ ((hc hd).2 hY ht ht')
  simpa only [neg_mul] using neg_le_neg hb

private theorem a51ocBasePos (hd : 1 ≤ d) :
    0 < weylConst 0 d * (1 + 6 * timeScale d 1 1) := by
  have hw : 0 < weylConst 0 d := weylConst_pos le_rfl d
  have ht : 0 < timeScale d 1 1 := timeScale_pos hd zero_le_one zero_lt_one
  positivity

/-- Every sufficiently large constant works simultaneously for
all open finite-volume sets and all energies in (0,1]. -/
private theorem a51ocUniform (hh : HeatComparison) (hc : CountError)
    (hs : StrictCountBound) (hd : 2 ≤ d) {B : ℝ}
    (hB : 58 * (weylConst 0 d * (1 + 6 * timeScale d 1 1)) ≤ B) :
    ObstacleCounts d (weylConst 0 d / weylConst 1 d) B := by
  have hd' : 1 ≤ d := by omega
  have hM := a51ocBasePos hd'
  have hB' : weylConst 0 d * (1 + 6 * timeScale d 1 1) ≤ B := by
    linarith only [hM, hB]
  intro Y hYo hYf t ht ht'
  rcases Y.eq_empty_or_nonempty with he | hne
  · subst Y
    -- The zero trial has cost zero on the empty set.
    have hz : loss (∅ : Set (Euc d)) 1 = 0 := by
      refine le_antisymm ?_ (loss_nonneg _ zero_le_one)
      simpa [vol] using loss_le_vol (∅ : Set (Euc d)) zero_le_one
    simp [vol, riesz, dirichletCount, rieszMean, hz]
  have hY : IsFiniteVolOpen Y :=
    ⟨hYo, hYo.measure_pos volume hne, hYf⟩
  have hD := loss_nonneg Y zero_le_one
  have hw := (weylConst_pos (show (0 : ℝ) ≤ 0 from le_rfl) d).le
  refine ⟨?_, ?_, ?_⟩
  · rw [a51ocCountGap Y t]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hB) hD).trans
      (a51ocCountLower hh hc hd hY ht ht')
  · exact a51ocMiddle hh hs hd hY ht
  · rw [a51ocOne Y ht, mul_assoc]
    calc
      _ ≤ weylConst 0 d * ((1 + 6 * timeScale d 1 1) * loss Y 1) :=
        mul_le_mul_of_nonneg_left (a51ocFirstUpper hh hd hY ht ht') hw
      _ = weylConst 0 d * (1 + 6 * timeScale d 1 1) * loss Y 1 :=
        (mul_assoc _ _ _).symm
      _ ≤ B * loss Y 1 := mul_le_mul_of_nonneg_right hB' hD

/-- The count input for Proposition A5.1 follows from our heat
comparison, count error and strict count estimate. The prescribed lower
threshold allows the same constant to be used for the trial estimate. -/
theorem obstacleCounts_proof (hh : HeatComparison) (hc : CountError)
    (hs : StrictCountBound) :
    ∀ d : ℕ, 2 ≤ d → ∀ B0 : ℝ, ∃ B ≥ B0, 0 < B ∧
      ObstacleCounts d (weylConst 0 d / weylConst 1 d) B := by
  intro d hd B0
  have hd' : 1 ≤ d := by omega
  let C := 58 * (weylConst 0 d * (1 + 6 * timeScale d 1 1))
  have hC : 0 < C := mul_pos (by norm_num) (a51ocBasePos hd')
  refine ⟨max B0 C, le_max_left _ _, hC.trans_le (le_max_right _ _), ?_⟩
  exact a51ocUniform hh hc hs hd (le_max_right B0 C)

end Drum
end
