-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileSegment

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Averaged segment comparison. -/

def Q (b : Bool) (H : Euc d → ℝ) (y n : Euc d) :=
  ∫ z, G z * max ⟪z,n⟫ 0 * average b H y z

def model (hd : 1 ≤ d) (b : Bool) (v H : Euc d → ℝ) (y : Euc d) :=
  ‖grad v y‖ * Q b H y (normal hd v y)

variable {H v : Euc d → ℝ} {U : Set (Euc d)} {n : Euc d}

theorem Probe.avg_right (ht : Probe H) (b : Bool) (y : Euc d) :
    Measurable (average b H y) :=
  (ht.avg_meas b).comp (measurable_const.prodMk measurable_id)

theorem Q_int (hp : Projections d) (ht : Probe H) (hn : ‖n‖ = 1) (b : Bool) (y : Euc d) :
    Integrable (fun z => G z * max ⟪z,n⟫ 0 * average b H y z) :=
  integrable_factor (positive_part hp hn).1 (ht.avg_right b y) (fun z => by
    rw [abs_of_nonneg (ht.avg_nn _ _ _)]; exact ht.avg_le _ _ _)

theorem Q_bound (hp : Projections d) (ht : Probe H) (hn : ‖n‖ = 1) (b : Bool) (y : Euc d) :
    0 ≤ Q b H y n ∧ Q b H y n ≤ phi 0 := by
  refine ⟨integral_nonneg fun z => mul_nonneg (mul_nonneg (G_pos z).le (le_max_right _ _))
    (ht.avg_nn _ _ _),?_⟩
  obtain ⟨hi,h⟩ := positive_part hp hn
  exact (integral_mono (Q_int hp ht hn b y) hi (fun z =>
    mul_le_of_le_one_right (mul_nonneg (G_pos z).le (le_max_right _ _))
      (ht.avg_le _ _ _))).trans_eq h

theorem flux_polar (hd : 1 ≤ d) (v : Euc d → ℝ) (y z : Euc d) :
    G z * flux v z y = ‖grad v y‖ * (G z * max ⟪z,normal hd v y⟫ 0) := by
  rw [mul_left_comm, mul_max_of_nonneg _ _ (norm_nonneg _),mul_zero,← real_inner_smul_right,
    normal, smul_unit]
  rfl

theorem flux_product (hd : 1 ≤ d) (hp : Projections d) (hv : Trial v) :
    Integrable (Function.uncurry fun y z => G z * flux v z y) (volume.prod volume) := by
  have hg := G_cont (d := d)
  have hgv := grad_cont hv
  have he (y : Euc d) : (∫ z, G z * flux v z y) = ‖grad v y‖ * phi 0 := by
    simp_rw [flux_polar hd,integral_const_mul]
    exact congrArg (‖grad v y‖ * ·) (positive_part hp (norm_unit hd _)).2
  refine prod_nonneg (by unfold Function.uncurry flux; fun_prop)
    (fun y z => mul_nonneg (G_pos z).le (flux_nn _ _ _)) ?_ ?_
  · intro y
    simp_rw [flux_polar hd]
    exact (positive_part hp (norm_unit hd _)).1.const_mul _
  · simp_rw [he]
    exact hv.grad_int.norm.mul_const _

theorem model_int (hd : 1 ≤ d) (hp : Projections d) (hv : Trial v)
    (ht : Probe H) (b : Bool) :
    Integrable (model hd b v H) ∧
    Integrable (fun z => G z * ∫ y, flux v z y * average b H y z) ∧
    (∫ y, model hd b v H y) = ∫ z, G z * ∫ y, flux v z y * average b H y z := by
  have hi : Integrable (Function.uncurry fun y z => G z * flux v z y * average b H y z)
      (volume.prod volume) := integrable_factor (flux_product hd hp hv) (ht.avg_meas b)
      (fun p => by
        rw [abs_of_nonneg (ht.avg_nn _ _ _)]
        exact ht.avg_le _ _ _)
  have he (y : Euc d) : (∫ z, G z * flux v z y * average b H y z) = model hd b v H y := by
    simp_rw [flux_polar hd,mul_assoc ‖grad v y‖,integral_const_mul]
    rfl
  have he' (z : Euc d) : (∫ y, G z * flux v z y * average b H y z) =
      G z * ∫ y, flux v z y * average b H y z := by simp_rw [mul_assoc,integral_const_mul]
  have hi1 := hi.integral_prod_left
  have hi2 := hi.integral_prod_right
  have h := integral_integral_swap hi
  simp only [Function.uncurry,he,he'] at hi1 hi2 h
  exact ⟨hi1,hi2,h⟩

theorem tested_int (hp : Projections d) (hU : IsFiniteVolOpen U)
    (ht : Probe H) (b : Bool) :
    Integrable (fun x => weight b U x * H x) ∧
    Integrable (fun z => G z * ∫ x, step b U z x * H x) ∧
    (∫ x, weight b U x * H x) = ∫ z, G z * ∫ x, step b U z x * H x := by
  have hi : Integrable (Function.uncurry fun z x => G z * step b U z x * H x)
      (volume.prod volume) :=
    integrable_factor (G_step_int hp hU b) (ht.1.comp measurable_snd) (fun _ => ht.abs_le _)
  have h := integral_integral_swap hi
  have h1 := hi.integral_prod_left
  simp only [Function.uncurry, mul_assoc,integral_const_mul] at h1
  have he (x : Euc d) : (∫ z, G z * step b U z x * H x) = weight b U x * H x := by
    rw [integral_mul_const,step_weight hp hU.1]
  simp_rw [he,mul_assoc,integral_const_mul] at h
  exact ⟨integrable_factor (weight_int hp hU b).1 ht.1 ht.abs_le,h1,h.symm⟩

theorem transport_upper (hd : 1 ≤ d) (hp : Projections d) (hU : IsFiniteVolOpen U)
    (hv : Trial v) (ht : Probe H) (b : Bool) :
    (∫ x, weight b U x * H x) ≤ (∫ y, model hd b v H y) + 2 * error U v := by
  obtain ⟨_,hi,he⟩ := tested_int hp hU ht b
  obtain ⟨_,hj,he'⟩ := model_int hd hp hv ht b
  have hk := hp.1.mul_const (2*error U v)
  have H0 := integral_mono hi (hj.add hk) (fun z => by
    simp only [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (segment hv hU ht b z) (G_pos z).le)
  rw [integral_add' hj hk,integral_mul_const,hp.2.2.1,one_mul] at H0
  rwa [he,he']

theorem Q_compl (hp : Projections d) (ht : Probe H) (hn : ‖n‖ = 1) (b : Bool) (y : Euc d) :
    Q b (fun x => 1-H x) y n = phi 0 - Q b H y n := by
  have h (z : Euc d) : average b (fun x => 1-H x) y z = 1 - average b H y z := by
    have hi : Integrable (fun _ : ℝ => (1:ℝ)) intervalVol :=
      integrableOn_const (by simp [unitInterval])
    unfold average
    rw [integral_sub hi (ht.avg_int b y z)]
    norm_num [intervalVol,unitInterval,Real.volume_real_Ioc]
  unfold Q
  simp_rw [h,mul_sub,mul_one]
  rw [integral_sub (positive_part hp hn).1 (Q_int hp ht hn b y), (positive_part hp hn).2]

theorem transport_lower (hd : 1 ≤ d) (hp : Projections d) (hU : IsFiniteVolOpen U)
    (hv : Trial v) (ht : Probe H) (b : Bool) :
    (∫ x, weight b U x) - perimeter v * phi 0 - 2 * error U v ≤
    (∫ x, weight b U x * H x) - (∫ y, model hd b v H y) := by
  have h := transport_upper hd hp hU hv ht.compl b
  have he (y : Euc d) : model hd b v (fun x => 1-H x) y =
      ‖grad v y‖ * phi 0 - model hd b v H y := by
    rw [model, Q_compl hp ht (show ‖normal hd v y‖ = 1 from norm_unit hd _), mul_sub]
    rfl
  simp_rw [he, mul_sub,mul_one] at h
  rw [integral_sub (weight_int hp hU b).1 (tested_int hp hU ht b).1,
    integral_sub (hv.grad_int.norm.mul_const _) (model_int hd hp hv ht b).1,integral_mul_const] at h
  unfold perimeter; linarith

theorem transport (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d)
    {U : ℕ → Set (Euc d)} {v H : ℕ → Euc d → ℝ} (hU : ∀ i, IsFiniteVolOpen (U i))
    (hf : Flat U) (hv : Approximate U v) (ht : ∀ i, Probe (H i)) (b : Bool) :
    Limit (scale U) (fun i => (∫ x, weight b (U i) x * H i x) - ∫ y, model hd b (v i) (H i) y) 0 := by
  have hlo := ((weight_limit hr hp hU hf b).sub (hv.2.2.mul_const (phi 0))).sub
    (hv.2.1.const_mul 2)
  have hhi := hv.2.1.const_mul 2
  rw [one_mul,sub_self,mul_zero,sub_zero] at hlo
  rw [mul_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [scale_pos hf] with i hi
    rw [← mul_div_assoc,div_mul_eq_mul_div,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (transport_lower hd hp (hU i) (hv.1 i) (ht i) b) hi.le
  · filter_upwards [scale_pos hf] with i hi
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      linarith [transport_upper hd hp (hU i) (hv.1 i) (ht i) b]) hi.le

end Profile
end Drum
end
