-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileDefs
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Basic facts about the unit normal density and its distribution. -/

theorem phi_pos (s : ℝ) : 0 < phi s := by unfold phi; positivity

theorem phi_le_one (s : ℝ) : phi s ≤ 1 := by
  have h : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  unfold phi
  exact (div_le_iff₀ (by positivity)).mpr ((Real.exp_le_one_iff.mpr (by nlinarith)).trans
    (by simpa using h))

theorem phi_even (s : ℝ) : phi (-s) = phi s := by simp [phi]

theorem phi_cont : Continuous phi := by unfold phi; fun_prop

theorem phi_int : Integrable phi := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  have he (x : ℝ) : -(x^2)/2 = -(1/2:ℝ)*x^2 := by ring
  unfold phi
  simp_rw [he]
  exact h.div_const _

theorem phi_mass : (∫ x, phi x) = 1 := by
  have he (x : ℝ) : -(x^2)/2 = -(1/2:ℝ)*x^2 := by ring
  unfold phi
  simp_rw [he]
  rw [integral_div,integral_gaussian,show Real.pi / (1/2) = 2*Real.pi by ring]
  exact div_self (by positivity)

theorem cdf_tail (x : ℝ) : (∫ y in Ioi x, phi y) = 1 - cdf x := by
  have h := integral_add_compl (μ := volume) (f := phi) (s := Iic x)
    measurableSet_Iic phi_int
  rw [compl_Iic,phi_mass] at h
  unfold cdf
  linarith

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have h := integral_comp_neg_Ioi x phi
  simp_rw [phi_even] at h
  exact h.symm.trans (cdf_tail x)

theorem cdf_half : cdf 0 = 1/2 := by
  have h := cdf_neg 0
  rw [neg_zero] at h
  linarith

theorem cdf_delta {x y : ℝ} (h : x ≤ y) :
    cdf y - cdf x = ∫ t in Ioc x y, phi t := by
  have he : Iic y = Iic x ∪ Ioc x y := by
    ext; simp; grind
  unfold cdf
  conv_lhs => lhs; rw [he]
  rw [setIntegral_union (by rw [Set.disjoint_left]; exact fun _ hx hy => hy.1.not_ge hx)
    measurableSet_Ioc phi_int.integrableOn phi_int.integrableOn,add_sub_cancel_left]

theorem cdf_mono : StrictMono cdf := by
  intro x y h
  rw [← sub_pos,cdf_delta h.le]
  have hn : 0 ≤ phi := fun t => (phi_pos t).le
  by_contra! hi
  have he := (integral_eq_zero_iff_of_nonneg hn phi_int.integrableOn).mp
    (le_antisymm hi (integral_nonneg hn))
  have hz : ∀ᵐ _ ∂volume.restrict (Ioc x y), False :=
    he.mono fun t ht => (phi_pos t).ne' ht
  have := (ae_iff.mp hz)
  simp [Real.volume_Ioc,h.not_ge] at this

theorem cdf_lip (x y : ℝ) : |cdf x - cdf y| ≤ |x-y| := by
  suffices H : ∀ a b : ℝ, a ≤ b → |cdf b - cdf a| ≤ |b-a| by
    rcases le_total x y with h|h
    · rw [abs_sub_comm,abs_sub_comm x]
      exact H x y h
    · exact H y x h
  intro a b hab
  rw [cdf_delta hab, ← intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (C:=1) (f:=phi) (fun t _ => by rw [Real.norm_of_nonneg (phi_pos t).le]; exact phi_le_one t)

theorem cdf_cont : Continuous cdf := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [Real.dist_eq] using cdf_lip x y

theorem cdf_pos (x : ℝ) : 0 < cdf x :=
  lt_of_le_of_lt (show 0 ≤ cdf (x-1) from integral_nonneg fun _ => (phi_pos _).le)
    (cdf_mono (by linarith))

theorem cdf_lt (x : ℝ) : cdf x < 1 := by linarith [cdf_pos (-x),cdf_neg x]

theorem cdf_top : Tendsto cdf atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => ∫ y, (Iic x).indicator phi y) atTop (𝓝 (∫ y, phi y)) := by
    refine tendsto_integral_filter_of_dominated_convergence phi
      (Eventually.of_forall fun x => (phi_cont.measurable.indicator measurableSet_Iic).aestronglyMeasurable)
      ?_ phi_int ?_
    · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
      by_cases h : y ∈ Iic x
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (phi_pos _).le]
      · rw [Set.indicator_of_notMem h,norm_zero]; exact (phi_pos _).le
    · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop y] with x hx
      exact (Set.indicator_of_mem (show y ∈ Iic x from hx) phi).symm
  simp_rw [integral_indicator measurableSet_Iic,phi_mass] at h
  exact h

theorem cdf_bot : Tendsto cdf atBot (𝓝 0) := by
  simpa only [Function.comp_def, cdf_neg,sub_sub_cancel,neg_neg,sub_self] using
    (cdf_top.comp tendsto_neg_atBot_atTop).const_sub 1

theorem phi_first : (∫ x in Ioi (0:ℝ), phi x * x) = phi 0 := by
  have hd (x : ℝ) : HasDerivAt (fun x => -phi x) (phi x * x) x := by
    unfold phi
    convert ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.div_const
      (Real.sqrt (2*Real.pi))).neg using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  have h : Tendsto (fun x => -phi x) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const
        (by norm_num : (0:ℝ)<2)))
    simpa only [phi,Function.comp_def,neg_div,zero_div,neg_zero] using
      (h0.div_const (Real.sqrt (2*Real.pi))).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg phi_cont.neg.continuousWithinAt
    (fun x _ => hd x) (fun x hx => mul_nonneg (phi_pos _).le (le_of_lt hx)) h]
  simp

theorem phi_first_int : IntegrableOn (fun x => phi x * x) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (phi_first.trans_ne (phi_pos 0).ne')

end Profile
end Drum
end
