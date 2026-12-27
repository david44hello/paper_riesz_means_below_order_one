-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksLarge

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U : Set (Euc d)}

def ComparisonAt (U : Set (Euc d)) (σ E : ℝ) : Prop :=
  riesz U σ E ≤ discrete U σ E ∧ (predict U 1 < E → riesz U σ E < discrete U σ E)

theorem first_cases (hf : FirstRanks) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {E σ : ℝ} (hs : 0 < σ) {n : ℕ} (hn : Cut U E n) (hn' : n ≤ d) :
    ComparisonAt U σ E := by
  have hfirst := (hf hd hU).1
  cases n with
  | zero =>
    have he : riesz U σ E = 0 := by rw [hn.sum hU hs le_rfl]; simp
    have hl := disc_partial hd hU E hs 1
    simp only [Finset.sum_range_one, xp, Nat.cast_zero, zero_add] at hl
    rw [ComparisonAt, he]
    exact ⟨(Real.rpow_nonneg (le_max_right _ _) _).trans hl,
      fun hp => (Real.rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr hp)) _).trans_le hl⟩
  | succ n =>
    have he := disc_partial hd hU E hs (n + 1)
    have ht : riesz U σ E < discrete U σ E := by
      rw [hn.sum hU hs le_rfl]
      refine lt_of_lt_of_le (Finset.sum_lt_sum ?_ ?_) he
      · intro i hi
        have hu := (hf hd hU).2 i ((Finset.mem_range.mp hi).trans_le hn')
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max (sub_le_sub_left hu _) le_rfl) hs.le
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have hv := (hn 0).mp (by omega)
        unfold yp xp
        rw [Nat.cast_zero, zero_add, max_eq_left (sub_nonneg.mpr hv.le),
          max_eq_left (sub_nonneg.mpr (hfirst.trans hv).le)]
        exact Real.rpow_lt_rpow (sub_nonneg.mpr hv.le) (sub_lt_sub_left hfirst _) hs
    exact ⟨ht.le, fun _ => ht⟩

theorem unit_comparison_gain (heat : HeatComparison) (hcount : CountError)
    (cap : CappedGap) (hlog : LogCap) (iso : Cheeger) (hb : Blanchi)
    (hf : FirstRanks) (ht : PlaneGain) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) : ComparisonAt U σ 1 := by
  obtain ⟨n, hn⟩ := cut_exists hd hU 1
  rcases le_or_gt n d with hl | hl
  · exact first_cases hf hd hU (by linarith) hn hl
  have hg : 0 < G U σ := by
    rcases le_total (X U) 6 with hx | hx
    · exact small_ranges_gain heat iso hb ht hd hU hn hl hx hs hs'
    exact large_ranges heat hcount cap hlog iso hb hd hU hx hs hs'
  exact ⟨(sub_pos.mp hg).le, fun _ => sub_pos.mp hg⟩

theorem unit_comparison (heat : HeatComparison) (hcount : CountError)
    (cap : CappedGap) (hlog : LogCap) (iso : Cheeger) (hb : Blanchi)
    (hf : FirstRanks) (ht : PlaneTable) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {σ : ℝ} (hs : 19 / 20 ≤ σ) (hs' : σ ≤ 1) : ComparisonAt U σ 1 :=
  unit_comparison_gain heat hcount cap hlog iso hb hf (planeGain_of_table ht) hd hU hs hs'

theorem P_dilate (hd : 2 ≤ d) {k t : ℝ} (hk : 0 < k) (hU : IsFiniteVolOpen U) (ht : 0 ≤ t) :
    predict (dilateSet k U) t = (k ^ 2)⁻¹ * predict U t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm := M_pos hU
  rw [predict, vol_dilateSet hk, mul_left_comm]
  change (t / (k ^ d * M U)) ^ (2 / (d : ℝ)) = (k ^ 2)⁻¹ * (t / M U) ^ (2 / (d : ℝ))
  rw [show t / (k ^ d * M U) = (t / M U) / k ^ d by ring,
    Real.div_rpow (div_nonneg ht hm.le) (by positivity), ← Real.rpow_natCast_mul hk.le,
    mul_div_cancel₀ _ hd'.ne', Real.rpow_two, div_eq_inv_mul]

private theorem scale_max {k : ℝ} (hk : 0 < k) (t σ : ℝ) :
    max (1 - (k ^ 2)⁻¹ * t) 0 ^ σ = ((k ^ 2)⁻¹) ^ σ * max (k ^ 2 - t) 0 ^ σ := by
  have hi : 0 < (k ^ 2)⁻¹ := by positivity
  rw [show 1 - (k ^ 2)⁻¹ * t = (k ^ 2)⁻¹ * (k ^ 2 - t)
        by rw [mul_sub, inv_mul_cancel₀ (by positivity)],
      ← mul_zero ((k ^ 2)⁻¹), ← mul_max_of_nonneg _ _ hi.le, Real.mul_rpow hi.le (le_max_right _ _),
      mul_zero]

theorem lift_unit (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {k σ : ℝ}
    (hk : 0 < k) (hs : 0 < σ) (hu : ComparisonAt (dilateSet k U) σ 1) :
    ComparisonAt U σ (k ^ 2) := by
  have hr : riesz (dilateSet k U) σ 1 = ((k ^ 2)⁻¹) ^ σ * riesz U σ (k ^ 2) := by
    rw [riesz, riesz, ite_eq_right hs.ne', ite_eq_right hs.ne', rieszMean, rieszMean,
      ite_eq_right (nonempty (dilate_open hU hk)).ne_empty, ite_eq_right (nonempty hU).ne_empty, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [dirichletEig0_dilateSet hk, zpow_neg, zpow_two, ← sq]
    exact scale_max hk _ _
  have ht : discrete (dilateSet k U) σ 1 = ((k ^ 2)⁻¹) ^ σ * discrete U σ (k ^ 2) := by
    rw [discrete, discrete, ite_eq_right hs.ne', ite_eq_right hs.ne', ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [P_dilate hd hk hU (by positivity)]
    exact scale_max hk _ _
  have hv : 0 < ((k ^ 2)⁻¹) ^ σ := by positivity
  rw [ComparisonAt, ht, hr, P_dilate hd hk hU zero_le_one, mul_le_mul_iff_right₀ hv,
    mul_lt_mul_iff_right₀ hv, inv_mul_lt_iff₀ (by positivity), mul_one] at hu
  exact hu

end PowerRanks
end Drum
end
