-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialStep

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {t : ℝ}

/-! The level iteration. Its constants depend on the dimension alone. -/

variable {v : ℕ → Euc d → ℝ} {I : Finset ℕ} {c : ℕ → ℝ}

def decay (d : ℕ) : ℝ := 4 * (2 : ℝ) ^ d
def freqScale (d : ℕ) : ℝ := 4096 * decay d
def height (d : ℕ) : ℝ := 128 * (freqScale d ^ d * unitVol d) + 1

theorem decay_gt (d : ℕ) : 1 < decay d := by
  unfold decay
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]

theorem freq_ge (d : ℕ) : 1 ≤ freqScale d := by unfold freqScale; linarith [decay_gt d]

theorem height_pos (d : ℕ) : 0 < height d := by
  have h := mul_nonneg (pow_nonneg (zero_le_one.trans (freq_ge d)) d) (unitVol_nonneg d)
  unfold height
  linarith

private theorem geom_bound (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ) :
    let P := (2:ℝ) ^ n
    let r := freqScale d * P * Real.sqrt t
    let δ := height d * Real.sqrt t / (4 * P)
    8 * (r ^ d * unitVol d) * (1 / decay d ^ n) ≤ δ ^ 2 := by
  intro P r δ
  have hP : 0 < P := by unfold P; positivity
  have hR := zero_le_one.trans (freq_ge d)
  have hv := unitVol_nonneg d
  have hD : decay d ^ n = P ^ 2 * P ^ d := by
    unfold decay P
    rw [mul_pow, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul, Nat.mul_comm 2 n, Nat.mul_comm d n]
  have hs : (Real.sqrt t) ^ d ≤ (Real.sqrt t) ^ 2 :=
    pow_le_pow_of_le_one (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt ht') hd
  have hC : 128 * (freqScale d ^ d * unitVol d) ≤ height d ^ 2 := by
    unfold height
    nlinarith [mul_nonneg (pow_nonneg hR d) hv]
  have hb := mul_le_mul hC hs (by positivity) (sq_nonneg _)
  unfold r δ
  rw [mul_pow, mul_pow, hD, div_pow, mul_pow, mul_pow]
  field_simp
  linarith only [hb]

private theorem coeff_bound (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (ht : 0 < t)
    (hc : ∑ i ∈ indices S t, c i ^ 2 ≤ 1) :
    ∑ i ∈ indices S t, shiftedCoeff S t c i ^ 2 ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) hc
  intro i hi
  have hp := dirichletEig0_nonneg S i
  have hb := ((mem_indices hd hS i).mp hi).le
  rw [shiftedCoeff, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using pow_le_pow_left₀ (div_nonneg hp ht.le) ((div_le_one ht).mpr hb) 2

private theorem levels_bound (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hv : Modes S v)
    (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ)
    (hc : ∑ i ∈ indices S t, c i ^ 2 ≤ 1) :
    mass (excess (height d * Real.sqrt t * (1 - 1 / (2:ℝ) ^ n))
      (mix v (indices S t) c)) ≤ 1 / decay d ^ n := by
  induction n generalizing c with
  | zero =>
    simp only [pow_zero, div_one, sub_self, mul_zero]
    have h : ∀ f : Euc d → ℝ, mass (excess 0 f) = mass f := by
      intro f
      simp [mass, excess]
    rw [h, hv.mix_mass]
    exact hc
  | succ n ih =>
    let P := (2:ℝ) ^ n
    let z := height d * Real.sqrt t
    have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hp := zero_lt_one.trans_le hP
    have hR := freq_ge d
    have hz : 0 < z := mul_pos (height_pos d) (Real.sqrt_pos.mpr ht)
    have hD := decay_gt d
    have ha : 0 ≤ z * (1 - 1 / P) :=
      mul_nonneg hz.le (sub_nonneg.mpr ((div_le_one hp).mpr hP))
    have hap : z * (1 - 1 / P) ≤ 4 * P * (z / (4 * P)) := by
      rw [mul_div_cancel₀ _ (by positivity : 4 * P ≠ 0)]
      exact mul_le_of_le_one_right hz.le (sub_le_self _ (by positivity))
    have hl : 4096 * decay d * P ^ 2 * t ≤ (freqScale d * P * Real.sqrt t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show freqScale d ≤ freqScale d ^ 2 by nlinarith) (sq_nonneg _)) ht.le
    have eq : z * (1 - 1 / (2:ℝ) ^ (n+1)) = z * (1 - 1 / P) + 2 * (z / (4 * P)) := by
      rw [pow_succ]
      change z * (1 - 1 / (P * 2)) = _
      field_simp
      ring
    change mass (excess (z * _) _) ≤ _
    rw [eq, pow_succ, ← div_div (1:ℝ) (decay d ^ n) (decay d)]
    exact level_step hv _ _ ht ht' ha (by positivity) (by positivity) (by positivity) hD.le hP
      hap hl (geom_bound hd ht ht' n) (ih hc) (ih (coeff_bound (by omega) hS ht hc))

theorem bounded_combo (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hv : Modes S v)
    (ht : 0 < t) (ht' : t ≤ 1) (hc : ∑ i ∈ indices S t, c i ^ 2 ≤ 1) :
    ∀ᵐ x ∂volume, |mix v (indices S t) c x| ≤ height d * Real.sqrt t := by
  let z := height d * Real.sqrt t
  let f := mix v (indices S t) c
  have hf := hv.mix_lp (indices S t) c
  have hz : 0 ≤ z := mul_nonneg (height_pos d).le (Real.sqrt_nonneg _)
  have htend : Tendsto (fun n : ℕ => 1 / decay d ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (decay_gt d))
  have hzero : mass (excess z f) = 0 := by
    apply le_antisymm _ (mass_nn _)
    refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
    have hn : 1 ≤ (2:ℝ) ^ n := one_le_pow₀ (by norm_num)
    have ha := mul_nonneg hz (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hn)).mpr hn))
    refine le_trans ?_ (levels_bound hd hS hv ht ht' n hc)
    refine integral_mono (sqInt (excess_lp hz hf)) (sqInt (excess_lp ha hf)) fun x => ?_
    apply pow_le_pow_left₀ (excess_nonneg _ _ _)
    exact max_le_max (sub_le_sub_left (mul_le_of_le_one_right hz
      (sub_le_self _ (by positivity))) _) le_rfl
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (sqInt (excess_lp hz hf))).mp hzero
  filter_upwards [h] with x hx
  have he : excess z f x = 0 := sq_eq_zero_iff.mp hx
  exact sub_nonpos.mp ((le_max_left (|f x| - z) 0).trans_eq he)


/-- Recover the whole diagonal on a common conull set by first
intersecting over countably many coefficient vectors. -/
theorem local_density (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hv : Modes S v)
    (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᵐ x ∂volume, ∑ i ∈ indices S t, v i x ^ 2 ≤ height d ^ 2 * t := by
  let I := indices S t
  let C := {c : ℕ → ℝ | ∑ i ∈ I, c i ^ 2 ≤ 1}
  obtain ⟨A, hA, ha⟩ := TopologicalSpace.exists_countable_dense (↥C)
  let _ : Countable A := hA.to_subtype
  have hf : ∀ c : A, ∀ᵐ x ∂volume, |mix v I c.val.val x| ≤ height d * Real.sqrt t :=
    fun c => bounded_combo hd hS hv ht ht' c.val.property
  filter_upwards [ae_all_iff.mpr hf] with x hx
  have hb : ∀ c : C, |mix v I c.val x| ≤ height d * Real.sqrt t := by
    let D := {c : C | |mix v I c.val x| ≤ height d * Real.sqrt t}
    have hcont : Continuous (fun c : C => |mix v I c.val x|) := by
      exact (continuous_finsetSum I fun i _ =>
        ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const).abs
    have hD : IsClosed D := isClosed_le hcont continuous_const
    have hsub : A ⊆ D := fun c hc => hx ⟨c, hc⟩
    exact fun c => closure_minimal hsub hD (ha c)
  let N := ∑ i ∈ I, v i x ^ 2
  by_cases hn : 0 < N
  · have hs : Real.sqrt N ^ 2 = N := Real.sq_sqrt hn.le
    let c := fun i => v i x / Real.sqrt N
    have hc : c ∈ C := by
      change ∑ i ∈ I, c i ^ 2 ≤ 1
      simp only [c, div_pow, hs, ← Finset.sum_div]
      exact (div_self hn.ne').le
    have he : mix v I c x = Real.sqrt N := by
      simp only [mix, c, div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      change N / Real.sqrt N = Real.sqrt N
      rw [div_eq_iff (Real.sqrt_pos.mpr hn).ne', ← sq, hs]
    have h := hb ⟨c, hc⟩
    change |mix v I c x| ≤ _ at h
    rw [he, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [hs, mul_pow, Real.sq_sqrt ht.le] at hsq
    exact hsq
  exact (not_lt.mp hn).trans (mul_nonneg (sq_nonneg _) ht.le)

end ObstacleTrial
end Drum
end
