-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingReturn
public import Drum.Proofs.MovingMoment

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A3. Resolvent loss by exponential averaging of the motion law. -/

variable {U : Set (Euc d)} {t : ℝ}

theorem content_nonneg (hr : Resolution d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    0 ≤ contentLoss U t := by
  let μ := Classical.epsilon (Resolves U)
  have hμ : Resolves U μ := Classical.epsilon_spec (hr U hU)
  let : IsFiniteMeasure μ := ⟨hμ.1 ▸ hU.2.2⟩
  have hz : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using hμ.2.1
  have h : (∫ x, Real.exp (-t*x) ∂μ) ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [hz] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hx)
  simpa [contentLoss,sub_nonneg,μ,vol,Measure.real,hμ.1] using h

theorem loss_integral (hr : Resolution d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    IntegrableOn (fun u => Real.exp (-u) * contentLoss U (t*u)) (Ioi (0:ℝ)) ∧
    loss U t = ∫ u in Ioi (0:ℝ), Real.exp (-u) * contentLoss U (t*u) := by
  obtain ⟨hi,he⟩ := laplace hr hU ht
  have hj := (integrableOn_exp_neg_Ioi 0).mul_const (vol U)
  have H (u : ℝ) : Real.exp (-u) * contentLoss U (t*u) = Real.exp (-u) * vol U -
      Real.exp (-u) * (vol U - contentLoss U (t*u)) := by ring
  simp_rw [H]
  refine ⟨hj.sub hi,?_⟩
  rw [integral_sub hj hi, integral_mul_const, integral_exp_neg_Ioi, ← he]
  simp

theorem content_le_loss (hr : Resolution d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    contentLoss U t ≤ Real.exp 2 * ((1+t) * loss U 1) := by
  obtain ⟨hi,he⟩ := loss_integral hr hU ht
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
  have h : Real.exp (-2) * contentLoss U t ≤ loss U t := by
    rw [he]
    calc
      _ = ∫ _ in Ioc (1:ℝ) 2, Real.exp (-2) * contentLoss U t := by
        norm_num [Real.volume_real_Ioc]
      _ ≤ ∫ u in Ioc (1:ℝ) 2, Real.exp (-u) * contentLoss U (t*u) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
          measurableSet_Ioc ?_
        intro u hu
        exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hu.2))
          (content_mono hr hU ht (le_mul_of_one_le_right ht.le hu.1.le))
          (content_nonneg hr hU ht) (Real.exp_pos _).le
      _ ≤ _ := by
        refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ => @hsub _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.exp_pos _).le (content_nonneg hr hU (mul_pos ht hu))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rcases le_total t 1 with h1 | h1
  · exact (loss_mono U ht.le h1).trans (by nlinarith [loss_nonneg U zero_le_one])
  · exact (loss_ratio U zero_lt_one h1).trans (by linarith [loss_nonneg U zero_le_one])

theorem average_coeff (ht : 0 < t) :
    (∫ u in Ioi (0:ℝ), Real.exp (-u) * Heat.content.coeff (t*u)) = Real.sqrt t := by
  have he (u : ℝ) : Real.exp (-u) * Heat.content.coeff (t*u) =
      (2 * Real.sqrt t / Real.sqrt Real.pi) * (kernel 1 u * u^((1:ℝ)/2)) := by
    rw [Heat.coeff, Real.sqrt_mul ht.le, kernel, neg_one_mul, ← Real.sqrt_eq_rpow]
    ring
  simp_rw [he]
  rw [integral_const_mul, (kernel_moment (by norm_num : (-1:ℝ) < 1/2) zero_lt_one).2,
    add_comm (1:ℝ) (1/2), Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Real.Gamma_one_half_eq,Real.one_rpow]
  field_simp

theorem average_loss {Y : ℕ → Set (Euc d)} {m : ℕ → ℝ} (hr : Resolution d)
    (hY : ∀ᶠ i in atTop, IsFiniteVolOpen (Y i)) (hm : ∀ᶠ i in atTop, 0 < m i)
    (hB : ∀ s : ℝ, 0 < s → Limit m (fun i => contentLoss (Y i) s) (Heat.content.coeff s))
    {C : ℝ} (hc : ∀ᶠ i in atTop, loss (Y i) 1 / m i ≤ C) (ht : 0 < t) :
    Limit m (fun i => loss (Y i) t) (Real.sqrt t) := by
  let F (i : ℕ) (u : ℝ) := Real.exp (-u) * contentLoss (Y i) (t*u) / m i
  let w (u : ℝ) := Real.exp (-u) * (1+t*u) * (Real.exp 2 * C)
  have hw : IntegrableOn w (Ioi (0:ℝ)) := by
    have h1 := (kernel_moment (by norm_num : (-1:ℝ) < 1) zero_lt_one).1
    have h2 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
      simpa only [kernel,neg_one_mul,Real.rpow_one] using h1
    refine (((integrableOn_exp_neg_Ioi 0).add (h2.const_mul t)).mul_const (Real.exp 2*C)).congr
      (Eventually.of_forall ?_)
    intro u
    simp only [Pi.add_apply,w]
    ring
  have hd : Tendsto (fun i => ∫ u in Ioi (0:ℝ), F i u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), Real.exp (-u) * Heat.content.coeff (t*u))) := by
    refine tendsto_integral_filter_of_dominated_convergence w ?_ ?_ hw ?_
    · filter_upwards [hY] with i hi using
        ((loss_integral hr hi ht).1.div_const (m i)).aestronglyMeasurable
    · filter_upwards [hY,hm,hc] with i hi hmi hci
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hp := mul_pos ht (show 0 < u from hu)
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
        (content_nonneg hr hi hp)) hmi.le)]
      calc
        _ ≤ Real.exp (-u) * (Real.exp 2 * ((1+t*u) * loss (Y i) 1)) / m i :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (content_le_loss hr hi hp) (Real.exp_pos _).le) hmi.le
        _ = Real.exp (-u) * (1+t*u) * (Real.exp 2 * (loss (Y i) 1 / m i)) := by ring
        _ ≤ w u := by unfold w; gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa only [F,mul_div_assoc] using (hB _ (mul_pos ht hu)).const_mul (Real.exp (-u))
  rw [average_coeff ht] at hd
  refine hd.congr' ?_
  filter_upwards [hY] with i hi
  unfold F
  rw [integral_div, ← (loss_integral hr hi ht).2]

variable {X Y : ℕ → Set (Euc d)} {m : ℕ → ℝ}

theorem loss_from_two (hj : HeatTraceComparison) (hd : 1 ≤ d) (hr : Resolution d)
    (hY : ∀ᶠ i in atTop, IsFiniteVolOpen (Y i)) (hm : ∀ᶠ i in atTop, 0 < m i)
    (hB : ∀ s : ℝ, 0 < s → Limit m (fun i => contentLoss (Y i) s) (Heat.content.coeff s))
    (hJ : Limit m (fun i => traceLoss (Y i) 6) (Heat.trace.coeff 6)) (ht : 0 < t) :
    Limit m (fun i => loss (Y i) t) (Real.sqrt t) := by
  refine average_loss hr hY hm hB (C := Heat.trace.coeff 6 + 1) ?_ ht
  filter_upwards [hY,hm,hJ.eventually (gt_mem_nhds (lt_add_one (Heat.trace.coeff 6)))]
    with i hi hmi he
  have h := (hj hd hi (by norm_num : 0 < (6:ℝ))).1
  norm_num only [div_self (by norm_num : (6:ℝ) ≠ 0)] at h
  exact (div_le_div_of_nonneg_right h hmi.le).trans (le_of_lt he)

theorem enlarged_heat (hj : HeatTraceComparison) (hd : 1 ≤ d) (hr : Resolution d)
    (hp : SmoothedProfiles d) (hl : PathLaws d)
    (hX : ∀ i, IsFiniteVolOpen (X i)) (hf : Flat X)
    (hY : ∀ i, IsFiniteVolOpen (Y i)) (h1 : ∀ i, X i ⊆ Y i)
    (h2 : ∀ i, smoothSet (X i) 0 ⊆ Y i) (hv : Limit (scale X) (fun i => vol (Y i \ X i)) 0)
    (q : Heat) (t : ℝ) (ht : 0 < t) :
    Limit (scale X) (fun i => q.value (Y i) t) (q.coeff t) := by
  have h := enlarged_direct hp hl hX hf hY h1 h2 hv
  cases q with
  | trace => exact h .trace (by simp) t ht
  | content => exact h .content (by simp) t ht
  | resolvent =>
    exact loss_from_two hj hd hr (Eventually.of_forall hY) (scale_pos hf)
      (h .content (by simp)) (h .trace (by simp) 6 (by norm_num)) ht

theorem gap_resolvent_nonneg (hr : Resolution d) (hk : KernelLaw d)
    {S : Set (Euc d)} (hS : IsFiniteVolOpen S) (hU : IsFiniteVolOpen U) (hu : U ⊆ S)
    (ht : 0 < t) : 0 ≤ gap .resolvent S U t := by
  rw [(gap_laplace hr hS hU ht).2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
  exact mul_nonneg (Real.exp_pos _).le (content_bridge hk hS hU hu (mul_pos ht hu')).1

end Moving
end Drum
end
