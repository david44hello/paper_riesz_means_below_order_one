-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileQuantile

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Projected half-spaces and the sharp first normal moment. -/

variable {n : Euc d}

def plane (n z : Euc d) : ℝ := if 0 < ⟪z,n⟫ then 1 else 0

theorem ind_cases (U : Set (Euc d)) (x : Euc d) : ind U x = 0 ∨ ind U x = 1 := by
  by_cases h : x ∈ U <;> simp [ind,h]

theorem ind_mem (U : Set (Euc d)) (x : Euc d) : 0 ≤ ind U x ∧ ind U x ≤ 1 := by
  rcases ind_cases U x with h|h <;> simp [h]

theorem ind_meas {U : Set (Euc d)} (hU : IsOpen U) : Measurable (ind U) :=
  measurable_const.indicator hU.measurableSet

theorem plane_meas (n : Euc d) : Measurable (plane n) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const

theorem plane_cases (n z : Euc d) : plane n z = 0 ∨ plane n z = 1 := by
  unfold plane; split <;> simp

theorem plane_bound (n z : Euc d) : |plane n z| ≤ 1 := by
  rcases plane_cases n z with h|h <;> simp [h]

theorem plane_avg (hp : Projections d) (hn : ‖n‖ = 1) (r : Euc d) :
    (∫ z, G (z-r) * plane n z) = cdf ⟪r,n⟫ := by
  let a := ⟪r,n⟫
  let f := (Ioi (-a)).indicator (fun _ => (1:ℝ))
  have he (s : ℝ) : phi s * f s = (Ioi (-a)).indicator phi s := by
    by_cases h : s ∈ Ioi (-a) <;> simp [f,h]
  have hi : Integrable (fun s => phi s * f s) := by
    simp_rw [he]
    exact phi_int.indicator measurableSet_Ioi
  have H := (hp.2.2.2.2 n hn f (measurable_const.indicator measurableSet_Ioi) hi).2
  simp_rw [he] at H
  rw [integral_indicator measurableSet_Ioi, cdf_tail,cdf_neg,sub_sub_cancel] at H
  rw [← integral_add_right_eq_self _ r]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall ?_)) H
  intro z
  have ha : 0 < ⟪z+r,n⟫ ↔ ⟪z,n⟫ ∈ Ioi (-a) := by
    rw [inner_add_left,Set.mem_Ioi]
    unfold a; constructor <;> intro <;> linarith
  dsimp only
  rw [add_sub_cancel_right]
  by_cases h : ⟪z,n⟫ ∈ Ioi (-a)
  · simp only [f,plane,ite_eq_left (ha.mpr h),Set.indicator_of_mem h]
  · simp only [f,plane,ite_eq_right (mt ha.mp h),Set.indicator_of_notMem h]

theorem thin_strip (hp : Projections d) (hn : ‖n‖ = 1) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z => G z * (Icc (-a) a).indicator (fun _ => (1:ℝ)) ⟪z,n⟫) ∧
    (∫ z, G z * (Icc (-a) a).indicator (fun _ => (1:ℝ)) ⟪z,n⟫) ≤ 2*a := by
  let f := (Icc (-a) a).indicator (fun _ => (1:ℝ))
  have he (s : ℝ) : phi s * f s = (Icc (-a) a).indicator phi s := by
    by_cases h : s ∈ Icc (-a) a <;> simp [f,h]
  have hi : Integrable (fun s => phi s * f s) := by
    simp_rw [he]
    exact phi_int.indicator measurableSet_Icc
  obtain ⟨hj,H⟩ := hp.2.2.2.2 n hn f (measurable_const.indicator measurableSet_Icc) hi
  refine ⟨hj, H.trans_le ?_⟩
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc]
  refine (setIntegral_mono_on phi_int.integrableOn (integrableOn_const (C := (1:ℝ)) (by simp))
    measurableSet_Icc (fun z _ => phi_le_one z)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
  ring

theorem phi_positive_part :
    Integrable (fun x : ℝ => phi x * max x 0) ∧
    (∫ x : ℝ, phi x * max x 0) = phi 0 := by
  have he : (fun x : ℝ => phi x * max x 0) =
      (Ioi (0:ℝ)).indicator (fun x => phi x * x) := by
    funext x
    by_cases h : 0 < x
    · simp [h,max_eq_left h.le]
    · simp [h,max_eq_right (not_lt.mp h)]
  rw [he, integral_indicator measurableSet_Ioi]
  exact ⟨phi_first_int.integrable_indicator measurableSet_Ioi,phi_first⟩

theorem positive_part (hp : Projections d) (hn : ‖n‖ = 1) :
    Integrable (fun z => G z * max ⟪z,n⟫ 0) ∧
    (∫ z, G z * max ⟪z,n⟫ 0) = phi 0 := by
  obtain ⟨hi,h⟩ := hp.2.2.2.2 n hn (fun s => max s 0) (by fun_prop) phi_positive_part.1
  exact ⟨hi,h.trans phi_positive_part.2⟩

theorem moment_int (hp : Projections d) (hn : ‖n‖ = 1) :
    Integrable (fun z => G z * ⟪z,n⟫) := by
  have H := (positive_part hp hn).1.sub (positive_part hp (show ‖-n‖ = 1 by simpa)).1
  refine H.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply,inner_neg_right,← mul_sub]
  rw [show max ⟪z,n⟫ 0 - max (-⟪z,n⟫) 0 = ⟪z,n⟫ by grind]

theorem density_product (z r : Euc d) :
    G (z-r)^2 = Real.exp (‖r‖^2) * G z * G (z-(r+r)) := by
  have h : -(‖z-r‖^2)/2 + -(‖z-r‖^2)/2 =
      ‖r‖^2 + -(‖z‖^2)/2 + -(‖z-(r+r)‖^2)/2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_right,real_inner_self_eq_norm_sq]
    ring
  unfold G
  rw [div_pow, sq (Real.exp _),← Real.exp_add,h,Real.exp_add,Real.exp_add]
  ring

theorem density_shift_bound (z r : Euc d) {a : ℝ} (ha : 0 < a) :
    G (z-r) ≤ Real.exp (‖r‖^2) / a * G z + a * G (z-(r+r)) := by
  let x := Real.exp (‖r‖^2)/a * G z
  let y := a * G (z-(r+r))
  have hx : 0 < x := mul_pos (by positivity) (G_pos _)
  have hy : 0 < y := mul_pos ha (G_pos _)
  have he : G (z-r)^2 = x*y := by
    rw [density_product]
    unfold x y
    field_simp
  change _ ≤ x+y
  nlinarith [sq_nonneg (x-y)]

end Profile
end Drum
end
