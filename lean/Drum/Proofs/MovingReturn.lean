-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingCost
public import Drum.Proofs.MovingHeat
public import Drum.Proofs.MovingGeometry

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A6. Returning from the exponential average to a pointwise heat gap.
Monotonicity and a right-hand time interval suffice. -/

variable {U S : Set (Euc d)} {t b : ℝ}

theorem content_mono (hr : Resolution d) (hU : IsFiniteVolOpen U) (ht : 0 < t) (hb : t ≤ b) :
    contentLoss U t ≤ contentLoss U b := by
  let μ := Classical.epsilon (Resolves U)
  have hμ : Resolves U μ := Classical.epsilon_spec (hr U hU)
  let : IsFiniteMeasure μ := ⟨hμ.1 ▸ hU.2.2⟩
  have hz : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using hμ.2.1
  have hi (s : ℝ) (hs : 0 < s) : Integrable (fun x => Real.exp (-s * x)) μ := by
    refine (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hz] with z h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) h)
  unfold contentLoss
  refine sub_le_sub_left (integral_mono_ae (hi b (ht.trans_le hb)) (hi t ht) ?_) _
  filter_upwards [hz] with z h
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem resolvent_control (hr : Resolution d) (hk : KernelLaw d)
    (hS : IsFiniteVolOpen S) (hU : IsFiniteVolOpen U) (hs : U ⊆ S)
    (ht : 0 < t) (hb : t < b) :
    ((vol S - vol U) + contentLoss U t - contentLoss S b) * ((b-t)*Real.exp (-b)) ≤
      gap .resolvent S U 1 := by
  let R := (vol S - vol U) + contentLoss U t - contentLoss S b
  obtain ⟨hi,he⟩ := gap_laplace hr hS hU zero_lt_one
  simp only [one_mul] at hi he
  rw [he]
  have hsub : Ioc t b ⊆ Ioi (0:ℝ) := fun _ hx => ht.trans hx.1
  calc
    _ = ∫ _ in Ioc t b, Real.exp (-b) * R := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hb.le, smul_eq_mul]
      unfold R; ring
    _ ≤ ∫ u in Ioc t b, Real.exp (-u) * gap .content S U u := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
        measurableSet_Ioc ?_
      intro u hu
      have h : R ≤ gap .content S U u := by
        simp only [R,gap,Heat.value]
        linarith [content_mono hr hU ht hu.1.le, content_mono hr hS (ht.trans hu.1) hu.2]
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu.2))
          (content_bridge hk hS hU hs (ht.trans hu.1)).1)
    _ ≤ _ := by
      refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ => @hsub _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (content_bridge hk hS hU hs hu).1

variable {X Y : ℕ → Set (Euc d)} {m : ℕ → ℝ}

theorem gap_limit_content (hr : Resolution d) (hk : KernelLaw d)
    (hY : ∀ i, IsFiniteVolOpen (Y i)) (hX : ∀ i, IsFiniteVolOpen (X i))
    (hsub : ∀ i, X i ⊆ Y i) (hm : ∀ᶠ i in atTop, 0 < m i)
    (hl : ∀ b : ℝ, 0 < b → Limit m (fun i => contentLoss (Y i) b) (Heat.content.coeff b))
    (hd : Limit m (fun i => gap .resolvent (Y i) (X i) 1) 0) (ht : 0 < t) :
    Limit m (fun i => gap .content (Y i) (X i) t) 0 := by
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [hm] with i hi using hc.trans_le
      (div_nonneg (content_bridge hk (hY i) (hX i) (hsub i) ht).1 hi.le)
  · intro c hc
    have h : Continuous (fun u => Heat.content.coeff u - Heat.content.coeff t) := by
      simp only [Heat.coeff]; fun_prop
    have h0 : ∀ᶠ b in 𝓝[>] t, t < b := self_mem_nhdsWithin
    have h' : Tendsto (fun u => Heat.content.coeff u - Heat.content.coeff t) (𝓝[>] t) (𝓝 0) := by
      simpa using (h.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    obtain ⟨b,hb,hc'⟩ := (h0.and (h'.eventually (gt_mem_nhds hc))).exists
    let A := (b-t)*Real.exp (-b)
    have ha : 0 < A := mul_pos (sub_pos.mpr hb) (Real.exp_pos _)
    have hh := (hd.div_const A).add ((hl b (ht.trans hb)).sub (hl t ht))
    rw [zero_div,zero_add] at hh
    filter_upwards [hm,hh.eventually (gt_mem_nhds hc')] with i hi hi'
    refine lt_of_le_of_lt ?_ hi'
    rw [div_right_comm _ (m i) A, ← sub_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hi.le
    have h1 := (le_div_iff₀ ha).mpr (resolvent_control hr hk (hY i) (hX i) (hsub i) ht hb)
    simp only [gap,Heat.value] at h1 ⊢
    linarith

theorem gap_limit_trace (hk : KernelLaw d)
    (hY : ∀ i, IsFiniteVolOpen (Y i)) (hX : ∀ i, IsFiniteVolOpen (X i))
    (hsub : ∀ i, X i ⊆ Y i) (hm : ∀ᶠ i in atTop, 0 < m i)
    (hc : ∀ b : ℝ, 0 < b → Limit m (fun i => gap .content (Y i) (X i) b) 0)
    (hlo : ∀ i, 0 ≤ gap .trace (Y i) (X i) t) (ht : 0 < t) :
    Limit m (fun i => gap .trace (Y i) (X i) t) 0 := by
  have h := (hc _ (half_pos ht)).const_mul (2 * (2:ℝ)^((d:ℝ)/2))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hm] with i hi using div_nonneg (hlo i) hi.le
  · filter_upwards [hm] with i hi
    have hu := (content_bridge hk (hY i) (hX i) (hsub i) (half_pos ht)).2
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hi.le

theorem gap_nonneg_trace (hk : KernelLaw d) (hS : IsFiniteVolOpen S) (hU : IsFiniteVolOpen U)
    (hs : U ⊆ S) (ht : 0 < t) : 0 ≤ gap .trace S U t := by
  obtain ⟨p,q,⟨_,hi,_,hp⟩,⟨_,hj,_,hq⟩,h⟩ := hk S U hS hU hs _ (half_pos ht)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hp hq
  have H := integral_mono hj hi (fun x => pow_le_pow_left₀ (h x).1 (h x).2.1 2)
  rw [← hq,← hp] at H
  simp only [gap,Heat.value,traceLoss]
  linarith only [mul_le_mul_of_nonneg_left H
    (show 0 ≤ (4*Real.pi*t)^((d:ℝ)/2) by positivity)]

end Moving
end Drum
end
