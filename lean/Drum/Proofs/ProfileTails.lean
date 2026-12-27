-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileLabels

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! A uniform lower bound for the crossing weight on points where a
fixed shifted average differs from the predicted half-space profile. -/

theorem factor_cont (b : Bool) : Continuous (factor b) := by
  unfold factor; cases b <;> simp <;> fun_prop

theorem factor_mem (b : Bool) {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) :
    0 ≤ factor b s ∧ factor b s ≤ 1 := by
  cases b <;> simp [factor,h,h']

theorem factor_mem_avg (hd : 1 ≤ d) (hp : Projections d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (b : Bool) (x : Euc d) :
    0 ≤ factor b (gaussianAverage U 1 x) ∧ factor b (gaussianAverage U 1 x) ≤ 1 :=
  factor_mem b (avg_range hd hp hU x).1.le (avg_range hd hp hU x).2.le

theorem factor_cdf (b : Bool) (s : ℝ) : factor b (cdf (sign b*s)) = 1-cdf s := by
  cases b <;> simp [factor, sign, cdf_neg]

theorem factor_difference (b : Bool) (x y : ℝ) : |x-y| = |factor b x - factor b y| := by
  cases b <;> simp [factor,abs_sub_comm]

theorem factor_shift (hp : Projections d) {U : Set (Euc d)} (hU : IsOpen U) (b : Bool)
    (x r : Euc d) :
    factor b (gaussianAverage U 1 (x+r)) =
      ∫ z, G (z-r) * factor b (ind U (x+z)) := by
  cases b
  · exact translated_average hU _ _
  · have hi : Integrable (fun z => G (z-r) * ind U (x+z)) :=
      integrable_factor (hp.1.comp_sub_right r)
        ((ind_meas hU).comp ((measurable_const (a := x)).add measurable_id))
        (fun z => by rw [abs_of_nonneg (ind_mem _ _).1]; exact (ind_mem _ _).2)
    simp only [factor,ite_true,mul_sub,mul_one]
    rw [integral_sub (hp.1.comp_sub_right r) hi,integral_sub_right_eq_self,hp.2.2.1,
      translated_average hU]

theorem factor_move (hp : Projections d) {U : Set (Euc d)} (hU : IsOpen U) (b : Bool)
    (x r : Euc d) {a : ℝ} (ha : 0 < a) :
    factor b (gaussianAverage U 1 (x+r)) ≤ Real.exp (‖r‖^2)/a *
      factor b (gaussianAverage U 1 x) + a := by
  have h0 := factor_shift hp hU b x 0
  simp only [add_zero,sub_zero] at h0
  rw [factor_shift hp hU b x r,h0]
  exact compare_shift hp ((factor_cont b).measurable.comp
    ((ind_meas hU).comp ((measurable_const (a:=x)).add measurable_id)))
    (fun z => factor_mem _ (ind_mem _ _).1 (ind_mem _ _).2) r ha

theorem pred_tail (b : Bool) (i : ℕ) {u R s r : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hr : |r| ≤ s)
    (h : factor b u < cdf (-(R+s))) :
    factor b (cdf (offset b i (quantile u)+r)) ≤ 1 - cdf R := by
  have hq := cdf_quantile hu hu'
  cases b
  · simp only [factor,Bool.false_eq_true,ite_false,offset] at h ⊢
    rw [← cdf_neg]
    have := cdf_mono.lt_iff_lt.mp (hq.trans_lt h)
    exact cdf_mono.monotone (by linarith [(abs_le.mp hr).2,min_le_left (quantile u) 0])
  · simp only [factor,ite_true,offset,cdf_neg] at h ⊢
    have hu'' : cdf (R+s) < cdf (quantile u) := by linarith
    apply sub_le_sub_left
    exact cdf_mono.monotone (by
      linarith [(abs_le.mp hr).1, cdf_mono.lt_iff_lt.mp hu'',
        le_max_left (quantile u) (1/((i:ℝ)+1))])

def predicted (hd : 1 ≤ d) (U : Set (Euc d)) (b : Bool) (i : ℕ) (z x : Euc d) :=
  cdf (offset b i (height U x) + ⟪z,direction hd U x⟫)

def fails (hd : 1 ≤ d) (U : Set (Euc d)) (b : Bool) (i : ℕ) (z : Euc d) (ε : ℝ) :=
  {x | ε ≤ |gaussianAverage U 1 (x+z) - predicted hd U b i z x|}

theorem fail_meas (hd : 1 ≤ d) (hp : Projections d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (b : Bool) (i : ℕ) (z : Euc d) (ε : ℝ) :
    MeasurableSet (fails hd U b i z ε) := by
  have hc := cdf_cont.measurable
  have ha := (gaussian_continuous hU).measurable
  have h := (offset_cont b i).measurable
  have hh := (height_cont hd hp hU).measurable
  have hn := direction_meas hd hp hU
  unfold fails predicted
  exact measurableSet_le measurable_const (by fun_prop)

theorem fail_weight (hd : 1 ≤ d) (hp : Projections d) (z : Euc d) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
      ∀ b i x, x ∈ fails hd U b i z ε → δ ≤ factor b (gaussianAverage U 1 x) := by
  let a := ε/4
  have ha : 0 < a := by unfold a; positivity
  let K := Real.exp (‖z‖^2)/a
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨R,hR⟩ := (cdf_top.eventually (lt_mem_nhds (show 1-a < 1 by linarith))).exists
  refine ⟨min (a/K) (cdf (-(R+‖z‖))), lt_min (div_pos ha hk) (cdf_pos _),?_⟩
  intro U hU b i x hx
  by_contra! hn
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hn
  have hv := factor_move hp hU.1 b x z ha
  have hs := (lt_div_iff₀ hk).mp h1
  have hn' : ‖direction hd U x‖ = 1 := norm_unit hd _
  have h3 := abs_real_inner_le_norm z (direction hd U x)
  rw [hn',mul_one] at h3
  obtain ⟨h4,h5⟩ := avg_range hd hp hU x
  have h6 : factor b (predicted hd U b i z x) ≤ 1-cdf R := pred_tail b i h4 h5 h3 h2
  have h7 := (factor_mem_avg hd hp hU b (x+z)).1
  have h8 : 0 ≤ factor b (predicted hd U b i z x) :=
    (factor_mem _ (cdf_pos _).le (cdf_lt _).le).1
  change ε ≤ |_ - predicted hd U b i z x| at hx
  rw [factor_difference b] at hx
  have h9 : ε = 4*a := by unfold a; ring
  change 1-a < cdf R at hR
  unfold K at hs
  exact hx.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

end Profile
end Drum
end
