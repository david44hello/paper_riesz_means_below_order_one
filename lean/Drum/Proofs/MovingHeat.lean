-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingTrace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A6, heat bridge. The only heat-kernel data here are fixed-domain facts.
All comparisons of the three gaps are proved below. -/

def KernelData (U : Set (Euc d)) (t : ℝ) (p : Euc d × Euc d → ℝ) : Prop :=
  Integrable p ∧ Integrable (fun x => p x ^ 2) ∧
  vol U - contentLoss U t = ∫ x, p x ∧
  heatTrace U (2 * t) = ∫ x, p x ^ 2

/-- Killed kernel domination, constant-vector integral and semigroup identity. See SharedHeat. -/
def KernelLaw (d : ℕ) : Prop :=
  ∀ S U : Set (Euc d), IsFiniteVolOpen S → IsFiniteVolOpen U → U ⊆ S →
    ∀ t : ℝ, 0 < t → ∃ p q : Euc d × Euc d → ℝ,
      KernelData S t p ∧ KernelData U t q ∧ ∀ x, 0 ≤ q x ∧ q x ≤ p x ∧
      p x ≤ ((4 * Real.pi * t) ^ ((d:ℝ)/2))⁻¹

/-- Spectral representation of the constant function. See FixedResolution. -/
def Resolution (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∃ μ, Resolves U μ

variable {S U : Set (Euc d)} {t : ℝ}

theorem content_bridge (h : KernelLaw d) (hS : IsFiniteVolOpen S)
    (hU : IsFiniteVolOpen U) (hu : U ⊆ S) (ht : 0 < t) :
    0 ≤ gap .content S U t ∧
    gap .trace S U (2*t) ≤ 2 * (2:ℝ)^((d:ℝ)/2) * gap .content S U t := by
  obtain ⟨p, q, ⟨hp, hp2, hp', hsp⟩, ⟨hq, hq2, hq', hsq⟩, hl⟩ := h S U hS hU hu t ht
  let A := (4 * Real.pi * t)^((d:ℝ)/2)
  have ha : 0 < A := by unfold A; positivity
  have H : gap .content S U t = ∫ x, p x - q x := by
    rw [integral_sub hp hq, ← hp', ← hq']
    simp only [gap, Heat.value]; ring
  have H' : gap .trace S U (2*t) =
      (2:ℝ)^((d:ℝ)/2) * A * ∫ x, p x ^ 2 - q x ^ 2 := by
    rw [integral_sub hp2 hq2, ← hsp, ← hsq]
    simp only [gap, Heat.value, traceLoss]
    rw [show 4 * Real.pi * (2*t) = 2 * (4 * Real.pi * t) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    unfold A
    ring
  rw [H, H']
  constructor
  · exact integral_nonneg fun x => sub_nonneg.mpr (hl x).2.1
  have hi : (∫ x, p x ^ 2 - q x ^ 2) ≤ 2 * A⁻¹ * ∫ x, p x - q x := by
    rw [← integral_const_mul]
    apply integral_mono (hp2.sub hq2) ((hp.sub hq).const_mul _)
    intro x
    dsimp
    rw [sq_sub_sq]
    obtain ⟨_, hx, hy⟩ := hl x
    exact mul_le_mul_of_nonneg_right (by change p x ≤ A⁻¹ at hy; linarith) (sub_nonneg.mpr hx)
  refine (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ (2:ℝ)^((d:ℝ)/2) * A)).trans_eq ?_
  field_simp

theorem laplace (hr : Resolution d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    IntegrableOn (fun u => Real.exp (-u) * (vol U - contentLoss U (t*u))) (Ioi (0:ℝ)) ∧
    vol U - loss U t = ∫ u in Ioi (0:ℝ), Real.exp (-u) * (vol U - contentLoss U (t*u)) := by
  let μ := Classical.epsilon (Resolves U)
  have hμ : Resolves U μ := Classical.epsilon_spec (hr U hU)
  let : IsFiniteMeasure μ := ⟨hμ.1 ▸ hU.2.2⟩
  have hz : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using hμ.2.1
  let ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hu : ∀ᵐ u ∂ν, 0 < u := ae_restrict_mem measurableSet_Ioi
  let f (u z : ℝ) := Real.exp (-u) * Real.exp (-(t*u)*z)
  have hf : Integrable (Function.uncurry f) (ν.prod μ) := by
    have h0 : Integrable (fun u => Real.exp (-u)) ν := integrableOn_exp_neg_Ioi 0
    refine (h0.comp_fst μ).mono' (Continuous.aestronglyMeasurable (by
      unfold f Function.uncurry; fun_prop)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_snd.ae hz] with x h1 h2
    simp only [Function.uncurry, f, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _)
      (Real.exp_pos _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
        exact neg_nonpos.mpr (mul_pos ht h1).le) h2))
  have H : (fun u => Real.exp (-u) * (vol U - contentLoss U (t*u))) =
      (fun u => ∫ z, f u z ∂μ) := by
    funext u
    unfold contentLoss f
    rw [sub_sub_cancel, integral_const_mul]
  rw [H]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [hμ.2.2 t ht, integral_integral_swap hf]
  refine integral_congr_ae ?_
  filter_upwards [hz] with z h
  have hneg : -(1+t*z) < 0 := by nlinarith
  have he (u : ℝ) : f u z = Real.exp (-(1+t*z)*u) := by
    unfold f; rw [← Real.exp_add]; congr 1; ring
  simp_rw [he]
  rw [integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

theorem gap_laplace (hr : Resolution d) (hS : IsFiniteVolOpen S)
    (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    IntegrableOn (fun u => Real.exp (-u) * gap .content S U (t*u)) (Ioi (0:ℝ)) ∧
    gap .resolvent S U t = ∫ u in Ioi (0:ℝ), Real.exp (-u) * gap .content S U (t*u) := by
  obtain ⟨hi, hi'⟩ := laplace hr hS ht
  obtain ⟨hj, hj'⟩ := laplace hr hU ht
  have h (q : Heat) (x : ℝ) : gap q S U x =
      (vol S - q.value S x) - (vol U - q.value U x) := by unfold gap; ring
  simp_rw [h, Heat.value, mul_sub (Real.exp _) (vol S - _) (vol U - _)]
  exact ⟨hi.sub hj, by rw [integral_sub hi hj, hi', hj']⟩

def contentFactor (d : ℕ) (t : ℝ) :=
  traceFactor d (2*t) / (2 * (2:ℝ)^((d:ℝ)/2))

theorem contentFactor_pos (d : ℕ) (ht : 0 < t) : 0 < contentFactor d t :=
  div_pos (traceFactor_pos _ (by positivity)) (by positivity)

theorem content_gap (hs : SignedBound) (hk : KernelLaw d) (hd : 1 ≤ d)
    (hS : IsFiniteVolOpen S) (hU : IsFiniteVolOpen U) (hu : U ⊆ S) (ht : 0 < t) :
    contentFactor d t * (riesz S 1 1 - riesz U 1 1) ≤ gap .content S U t := by
  unfold contentFactor
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (gap _ _ _ _)]
  exact (trace_gap hs hd (by positivity) hS hU hu).trans (content_bridge hk hS hU hu ht).2

theorem all_gaps (hs : SignedBound) (hk : KernelLaw d) (hr : Resolution d) (hd : 1 ≤ d)
    (ht : 0 < t) : ∃ a : ℝ, 0 < a ∧ ∀ S U : Set (Euc d),
    IsFiniteVolOpen S → IsFiniteVolOpen U → U ⊆ S → 0 ≤ riesz S 1 1 - riesz U 1 1 →
    ∀ q : Heat, a * (riesz S 1 1 - riesz U 1 1) ≤ gap q S U t := by
  let w (u : ℝ) := Real.exp (-u) * contentFactor d (t*u)
  have hw : ContinuousOn w (Icc 1 2) := by
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    unfold w contentFactor traceFactor
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  obtain ⟨v, hv, hv'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hw
  have hvp : 0 < w v := mul_pos (Real.exp_pos _) (contentFactor_pos _ (mul_pos ht
    (zero_lt_one.trans_le hv.1)))
  refine ⟨min (traceFactor d t) (min (contentFactor d t) (w v)),
    lt_min (traceFactor_pos _ ht) (lt_min (contentFactor_pos _ ht) hvp), ?_⟩
  intro S U hS hU hu hR q
  cases q with
  | trace =>
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hR).trans (trace_gap hs hd ht hS hU hu)
  | content =>
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR).trans
      (content_gap hs hk hd hS hU hu ht)
  | resolvent =>
    refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hR).trans ?_
    obtain ⟨hi, he⟩ := gap_laplace hr hS hU ht
    rw [he]
    let R := riesz S 1 1 - riesz U 1 1
    have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
    calc
      _ = ∫ _ in Ioc (1:ℝ) 2, w v * R := by norm_num [R, Real.volume_real_Ioc]
      _ ≤ ∫ u in Ioc (1:ℝ) 2, Real.exp (-u) * gap .content S U (t*u) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
          measurableSet_Ioc ?_
        intro u hu'
        refine (mul_le_mul_of_nonneg_right (hv' (Ioc_subset_Icc_self hu')) hR).trans ?_
        unfold w
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (content_gap hs hk hd hS hU hu
          (mul_pos ht (hsub hu'))) (Real.exp_pos _).le
      _ ≤ _ := by
        refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall fun _ => @hsub _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
        exact mul_nonneg (Real.exp_pos _).le (content_bridge hk hS hU hu (mul_pos ht hu')).1

end Moving
end Drum
end
