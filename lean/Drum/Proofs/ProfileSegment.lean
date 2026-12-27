-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileCross

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! A2 segment comparison on a smooth approximant. -/
variable {v : Euc d → ℝ} {U : Set (Euc d)}

def line (b : Bool) (z x : Euc d) (l : ℝ) := x - (1-l) • disp b z

theorem along_line (hv : Trial v) (b : Bool) (x z : Euc d) :
    sign b * (v x - v (x - disp b z)) =
    ∫ l in Ioc (0:ℝ) 1, ⟪z,grad v (line b z x l)⟫ := by
  have h (l : ℝ) : HasDerivAt (line b z x) (disp b z) l := by
    unfold line
    simpa only [sub_zero,zero_sub,neg_smul,one_smul,neg_neg] using!
      (hasDerivAt_const l x).sub (((hasDerivAt_const l 1).sub
        (hasDerivAt_id' l)).smul_const (disp b z))
  have he (l : ℝ) : HasDerivAt (fun t => sign b * v (line b z x t))
      ⟪z,grad v (line b z x l)⟫ l := by
    have H := (HasFDerivAt.comp_hasDerivAt l
      ((hv.smooth.differentiable one_ne_zero) _).hasFDerivAt (h l)).const_mul (sign b)
    rw [← grad_dot, disp, real_inner_smul_right, ← mul_assoc,
      show sign b * sign b = 1 by cases b <;> norm_num [sign],one_mul,real_inner_comm] at H
    exact H
  have hg := grad_cont hv
  have hi : Continuous (fun l => ⟪z,grad v (line b z x l)⟫) := by unfold line; fun_prop
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun l _ => he l) (hi.intervalIntegrable _ _)]
  simp [line,mul_sub]

def flux (v : Euc d → ℝ) (z x : Euc d) := max ⟪z,grad v x⟫ 0
def back (b : Bool) (z y : Euc d) (l : ℝ) := y + (1-l) • disp b z

theorem flux_nn (v : Euc d → ℝ) (z y : Euc d) : 0 ≤ flux v z y := le_max_right _ _

theorem flux_cont (hv : Trial v) (z : Euc d) : Continuous (flux v z) := by
  have := grad_cont hv; unfold flux; fun_prop

theorem flux_le (v : Euc d → ℝ) (z y : Euc d) :
    flux v z y ≤ ‖z‖ * ‖grad v y‖ :=
  max_le ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (by positivity)

theorem flux_int (hv : Trial v) (z : Euc d) : Integrable (flux v z) := by
  refine (hv.grad_int.norm.const_mul ‖z‖).mono' (flux_cont hv z).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (flux_nn _ _ _)]
    exact flux_le _ _ _

theorem flux_shift_int (hv : Trial v) (b : Bool) (z x : Euc d) :
    IntegrableOn (fun l => flux v z (line b z x l)) (Ioc (0:ℝ) 1) :=
  ((flux_cont hv z).comp (show Continuous (line b z x) by unfold line; fun_prop)).continuousOn
    |>.integrableOn_Icc |>.mono_set Ioc_subset_Icc_self

theorem step_flux (hv : Trial v) (b : Bool) (U : Set (Euc d)) (z x : Euc d) :
    step b U z x ≤ (∫ l in Ioc (0:ℝ) 1, flux v z (line b z x l)) +
      |v x - ind U x| + |v (x-disp b z) - ind U (x-disp b z)| := by
  have h : sign b * (v x - v (x - disp b z)) ≤
      ∫ l in Ioc (0:ℝ) 1, flux v z (line b z x l) := by
    rw [along_line hv]
    have hg := grad_cont hv
    have hi : Continuous (fun l => ⟪z,grad v (line b z x l)⟫) := by unfold line; fun_prop
    exact integral_mono (hi.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (flux_shift_int hv b z x) (fun _ => le_max_left _ _)
  refine max_le ?_ (add_nonneg (add_nonneg (integral_nonneg fun _ => flux_nn _ _ _)
    (abs_nonneg _)) (abs_nonneg _))
  have H (a c : ℝ) : sign b * (a-c) ≤ |a-c| ∧ sign b * (c-a) ≤ |a-c| := by
    cases b <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_mul] <;>
      constructor <;> linarith [le_abs_self (a-c),neg_le_abs (a-c)]
  linarith [(H (v x) (ind U x)).2,
    (H (v (x-disp b z)) (ind U (x-disp b z))).1]

def Probe (H : Euc d → ℝ) : Prop := Measurable H ∧ ∀ x, 0 ≤ H x ∧ H x ≤ 1

variable {H : Euc d → ℝ}

theorem Probe.abs_le (h : Probe H) (x : Euc d) : |H x| ≤ 1 := by
  rw [abs_of_nonneg (h.2 _).1]; exact (h.2 _).2

theorem Probe.compl (h : Probe H) : Probe (fun x => 1-H x) :=
  ⟨measurable_const.sub h.1,fun x =>
    ⟨sub_nonneg.mpr (h.2 x).2, sub_le_self _ (h.2 x).1⟩⟩

abbrev unitInterval := Ioc (0:ℝ) 1
abbrev intervalVol : Measure ℝ := volume.restrict unitInterval

def average (b : Bool) (H : Euc d → ℝ) (y z : Euc d) :=
  ∫ l in unitInterval, H (back b z y l)

theorem Probe.avg_int (h : Probe H) (b : Bool) (y z : Euc d) :
    Integrable (fun l => H (back b z y l)) intervalVol := by
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) intervalVol := integrableOn_const (by simp [unitInterval])
  refine hi.mono' (h.1.comp (show Measurable (back b z y) by unfold back; fun_prop)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun l => h.abs_le _

theorem Probe.avg_nn (h : Probe H) (b : Bool) (y z : Euc d) : 0 ≤ average b H y z :=
  integral_nonneg fun _ => (h.2 _).1

theorem Probe.avg_le (h : Probe H) (b : Bool) (y z : Euc d) : average b H y z ≤ 1 := by
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) intervalVol := integrableOn_const (by simp [unitInterval])
  refine (integral_mono (h.avg_int b y z) hi (fun _ => (h.2 _).2)).trans_eq ?_
  norm_num [intervalVol,unitInterval,Real.volume_real_Ioc]

theorem Probe.avg_meas (h : Probe H) (b : Bool) :
    Measurable (Function.uncurry (average b H)) := by
  let f (w : (Euc d × Euc d) × ℝ) := H (back b w.1.2 w.1.1 w.2)
  have hm : Measurable f := h.1.comp (by unfold back disp; fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem weighted_flux_change (hv : Trial v) (ht : Probe H) (b : Bool) (z : Euc d) :
    Integrable (fun x => (∫ l in unitInterval, flux v z (line b z x l)) * H x) ∧
    (∫ x, (∫ l in unitInterval, flux v z (line b z x l)) * H x) =
      ∫ y, flux v z y * average b H y z := by
  let μ := intervalVol
  have : IsFiniteMeasure μ := ⟨by simp [μ,intervalVol,unitInterval]⟩
  have hc := flux_cont hv z
  have hi : Integrable (Function.uncurry (fun l x => flux v z (line b z x l))) (μ.prod volume) := by
    apply prod_nonneg
    · unfold Function.uncurry line; fun_prop
    · exact fun _ _ => flux_nn _ _ _
    · exact fun l => (flux_int hv z).comp_sub_right _
    · simp only [line,integral_sub_right_eq_self]
      exact integrable_const _
  have hj : Integrable (Function.uncurry (fun l x => flux v z (line b z x l) * H x))
      (μ.prod volume) :=
    integrable_factor hi (ht.1.comp measurable_snd) (fun _ => ht.abs_le _)
  have hk : Integrable (Function.uncurry (fun l y => flux v z y * H (back b z y l)))
      (μ.prod volume) :=
    integrable_factor ((flux_int hv z).comp_snd μ)
      (ht.1.comp (by unfold back; fun_prop)) (fun _ => ht.abs_le _)
  refine ⟨integrable_factor hi.integral_prod_right ht.1 ht.abs_le,?_⟩
  unfold average
  simp_rw [← integral_mul_const,← integral_const_mul]
  rw [← integral_integral_swap hj,← integral_integral_swap hk]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro l
  dsimp only
  rw [← integral_add_right_eq_self (fun x => flux v z (line b z x l)*H x) ((1-l) • disp b z)]
  simp [line,back]

theorem segment (hv : Trial v) (hU : IsFiniteVolOpen U) (ht : Probe H)
    (b : Bool) (z : Euc d) :
    (∫ x, step b U z x * H x) ≤ (∫ y, flux v z y * average b H y z) + 2*error U v := by
  obtain ⟨hi,he⟩ := weighted_flux_change hv ht b z
  have herr : Integrable (fun x => |v x - ind U x|) := (hv.int.sub (ind_int hU)).abs
  have hm := integral_mono (integrable_factor (step_int hU b z).1 ht.1 ht.abs_le)
    ((hi.add herr).add (herr.comp_sub_right (disp b z))) (by
      intro x
      dsimp only [Pi.add_apply]
      have hx := ht.2 x
      have h1 := mul_le_mul_of_nonneg_right (step_flux hv b U z x) hx.1
      rw [add_mul,add_mul] at h1
      exact h1.trans (add_le_add (add_le_add le_rfl
        (mul_le_of_le_one_right (abs_nonneg _) hx.2))
        (mul_le_of_le_one_right (abs_nonneg _) hx.2)))
  rw [integral_add' (hi.add herr) (herr.comp_sub_right (disp b z)),integral_add' hi herr,
    integral_sub_right_eq_self (fun x => |v x - ind U x|) _,he] at hm
  exact hm.trans_eq (by unfold error; ring)

end Profile
end Drum
end
