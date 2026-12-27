-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Subunit
public import Drum.Proofs.LogCap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


/-- Integration by parts for the capped weight. The primitive need only
be absolutely continuous, so jumps at eigenvalues pose no problem. -/
theorem capped_weight : CapComparison := by
  intro f ν σ z A C hν hs hs1 hz hz1 hA hC hf hwf hl ht hp
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  let w := layer σ 1
  let b := w z
  let I (t : ℝ) := t ^ ν / (1-t)
  have hsub : Set.uIcc 0 z ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hz.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hz1.le
  have hsub' : Set.uIcc z 1 ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hz1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hz.le le_rfl
  have hf' := hf.mono_set hsub
  have hzero : (0:ℝ) ∈ Set.uIcc 0 z := left_mem_uIcc
  have hF : AbsolutelyContinuousOnInterval F 0 z :=
    hf'.absolutelyContinuousOnInterval_intervalIntegral hzero
  have hx (x : ℝ) (h : x ∈ Set.uIcc 0 z) : 0 < 1-x := by
    rw [uIcc_of_le hz.le] at h
    exact sub_pos.mpr (lt_of_le_of_lt h.2 hz1)
  have hw : AbsolutelyContinuousOnInterval w 0 z := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    refine contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne ?_)
    exact fun x h => (hx x h).ne'
  have hd (x : ℝ) (h : x ∈ Set.uIcc 0 z) : deriv w x = (1-σ) * w x / (1-x) := by
    have he : HasDerivAt (fun t : ℝ => (1-t) ^ (σ-1))
        ((0-1)*(σ-1)*(1-x) ^ (σ-1-1)) x :=
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).rpow_const (Or.inl (hx x h).ne')
    have he' := (he.const_mul σ).deriv
    unfold w layer
    rw [he', Real.rpow_sub_one (hx x h).ne']
    ring
  have hI : IntervalIntegrable I volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ (by fun_prop) (fun x h => (hx x h).ne')
    exact (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ ν))).continuousOn
  have hle : (∫ t in (0:ℝ)..z, deriv w t * F t) ≤
      (1-σ)*b*7*A * (∫ t in (0:ℝ)..z, I t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hz.le
      (hw.intervalIntegrable_deriv.mul_continuousOn hF.continuousOn) (hI.const_mul _)
    intro x hx'
    have hu : x ∈ Set.uIcc 0 z := by rwa [uIcc_of_le hz.le]
    have hi := hx x hu
    have hδ := sub_pos.mpr hs1
    have hw0 : 0 ≤ w x := mul_nonneg hs.le (Real.rpow_nonneg hi.le _)
    have hwle : w x ≤ b := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hz1) (by linarith [hx'.2])
        (sub_nonpos.mpr hs1.le)) hs.le
    rw [hd x hu]
    calc
      _ ≤ (1-σ)*w x/(1-x) * (7*x^ν*A) :=
        mul_le_mul_of_nonneg_left (hp x hx') (by positivity)
      _ ≤ (1-σ)*b/(1-x) * (7*x^ν*A) := by
        have hx0 := hx'.1
        gcongr
      _ = _ := by unfold I; ring
  have hfirst : (∫ t in (0:ℝ)..z, w t * f t) =
      b * F z - (∫ t in (0:ℝ)..z, deriv w t * F t) := by
    have heq : (∫ t in (0:ℝ)..z, w t * f t) =
        (∫ t in (0:ℝ)..z, w t * deriv F t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hf'.ae_hasDerivAt_integral] with x h hmem
      rw [show deriv F x = f x from (h (uIoc_subset_uIcc hmem) _ hzero).deriv]
    rw [heq, hw.integral_mul_deriv_eq_deriv_mul hF, show F 0 = 0 from
      intervalIntegral.integral_same, mul_zero, sub_zero]
  have htail : (∫ t in z..1, w t) = (1-z)^σ := by
    unfold w layer
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (σ-1)) 1, sub_self, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hs.ne', sub_zero, mul_div_cancel₀ _ hs.ne']
  have hw' : IntervalIntegrable w volume z 1 := (layer_int hs 1).mono_set hsub'
  have hg : IntervalIntegrable (fun x => w x * f x) volume z 1 := hwf.mono_set hsub'
  have hf'' := hf.mono_set hsub'
  have hsecond : b * (∫ t in z..1, f t) - C * (1-σ) * (1-z)^σ ≤ ∫ t in z..1, w t * f t := by
    have hdom : (∫ t in z..1, b*f t - C*(w t - b)) ≤ (∫ t in z..1, w t * f t) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hz1.le
        ((hf''.const_mul b).sub ((hw'.sub intervalIntegrable_const).const_mul C)) hg
      intro x h
      have hwle : b ≤ w x := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr h.2) (by linarith [h.1])
          (sub_nonpos.mpr hs1.le)) hs.le
      have hx' := hl x ⟨hz.trans h.1, h.2⟩
      nlinarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hwle)]
    rw [intervalIntegral.integral_sub (hf''.const_mul b)
      ((hw'.sub intervalIntegrable_const).const_mul C),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hw' intervalIntegrable_const, htail,
      intervalIntegral.integral_const, smul_eq_mul] at hdom
    have he : (1-z) * b = σ * (1-z) ^ σ := by
      unfold b w layer
      rw [Real.rpow_sub_one (sub_pos.mpr hz1).ne']
      field_simp
    rw [he] at hdom
    linarith
  have hfz : F z + (∫ t in z..1, f t) = A :=
    (intervalIntegral.integral_add_adjacent_intervals hf' hf'').trans ht
  change b * A * (1-7*(1-σ)*(∫ t in (0:ℝ)..z, I t)) -
    C*(1-σ)*(1-z)^σ ≤ ∫ t in (0:ℝ)..1, w t * f t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (fun x => w x * f x) volume 0 z from hwf.mono_set hsub) hg, hfirst]
  linarith only [hsecond, hle, congrArg (fun v => b * v) hfz]

end Drum
end
