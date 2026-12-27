-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount
public import Drum.Proofs.ChordAverageMeasure

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace ChordAverage
variable {n : ℕ}


/-- The two pieces in W and the common denominator of ceWeight. -/
inductive Part where
  | inside | outside | mass

def diff (a b : ℝ) := (√b - √a) ^ 2 / √|a|

def value (m : Part) (a b : ℝ) : ℝ :=
  match m with
  | .inside => if 0 < a then diff a b else 0
  | .outside => if a < 0 then diff a b else 0
  | .mass => √a

section
variable {X : Type} [NormedAddCommGroup X]

def kernel (m : Part) (z p : X) :=
  value m (1 - ‖p‖ ^ 2) (1 - ‖p+z‖ ^ 2)

theorem kernel_nonneg (m : Part) (z p : X) : 0 ≤ kernel m z p := by
  cases m <;> simp only [kernel,value,diff] <;> try split
  all_goals positivity

theorem diff_scale (a b t : ℝ) (ht : 0 < t) :
    diff (t ^ 2 * a) (t ^ 2 * b) = t * diff a b := by
  unfold diff
  rw [abs_mul,abs_of_nonneg (sq_nonneg t),sqrt_mul (sq_nonneg t),
    sqrt_mul (sq_nonneg t),sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le,← mul_sub,mul_pow]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem value_scale (m : Part) (a b t : ℝ) (ht : 0 < t) :
    value m (t ^ 2 * a) (t ^ 2 * b) = t * value m a b := by
  have hp := sq_pos_of_pos ht
  have h1 : 0 < t ^ 2 * a ↔ 0 < a := by
    simpa using (show t ^ 2 * 0 < t ^ 2 * a ↔ 0 < a from mul_lt_mul_iff_right₀ hp)
  have h2 : t ^ 2 * a < 0 ↔ a < 0 := by
    simpa using (show t ^ 2 * a < t ^ 2 * 0 ↔ a < 0 from mul_lt_mul_iff_right₀ hp)
  cases m with
  | mass => simp only [value,sqrt_mul hp.le,Real.sqrt_sq ht.le]
  | inside => simp [value,h1,diff_scale a b t ht,mul_ite]
  | outside => simp [value,h2,diff_scale a b t ht,mul_ite]

theorem value_zero (m : Part) {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    value m a b = 0 := by
  cases m <;> simp [value,diff,Real.sqrt_eq_zero_of_nonpos ha,Real.sqrt_eq_zero_of_nonpos hb]

theorem norm_sq_lt (p : X) : 0 < 1 - ‖p‖ ^ 2 ↔ ‖p‖ < 1 := by
  constructor <;> intro h <;> nlinarith [norm_nonneg p]

theorem norm_sq_gt (p : X) : 1 - ‖p‖ ^ 2 < 0 ↔ 1 < ‖p‖ := by
  constructor <;> intro h <;> nlinarith [norm_nonneg p]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem kernel_meas (m : Part) : Measurable (Function.uncurry (kernel (X := X) m)) := by
  have h1 : Measurable (fun p : X × X => 1 - ‖p.2‖ ^ 2) := by fun_prop
  have h2 : Measurable (fun p : X × X => 1 - ‖p.2+p.1‖ ^ 2) := by fun_prop
  have hd : Measurable (fun p : X × X => diff (1 - ‖p.2‖ ^ 2) (1 - ‖p.2+p.1‖ ^ 2)) := by
    unfold diff
    fun_prop
  cases m with
  | mass => exact h1.sqrt
  | inside => exact Measurable.ite (measurableSet_lt measurable_const h1) hd measurable_const
  | outside => exact Measurable.ite (measurableSet_lt h1 measurable_const) hd measurable_const

theorem kernel_meas_at (m : Part) (z : X) : Measurable (kernel m z) :=
  (kernel_meas m).comp (measurable_const.prodMk measurable_id)

end

section
variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]

def total (m : Part) (z : X) := ∫ p, kernel m z p

theorem total_inside (z : X) : total .inside z = ceMinus z := by
  unfold total ceMinus ceI
  rw [← integral_indicator (measurableSet_lt (by fun_prop) measurable_const)]
  simp only [kernel,value,norm_sq_lt,diff,Set.indicator,Set.mem_ofPred_eq]

theorem total_outside (z : X) : total .outside z = cePlus z := by
  unfold total cePlus ceI
  rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  simp only [kernel,value,norm_sq_gt,diff,Set.indicator,Set.mem_ofPred_eq]

omit [BorelSpace X] in
theorem total_mass (z : X) : total .mass z = ∫ p : X, √(1 - ‖p‖ ^ 2) := rfl

end

theorem total_meas (m : Part) : Measurable (total (X := ℝ) m) :=
  (kernel_meas m).stronglyMeasurable.integral_prod_right.measurable

theorem ceW_meas : Measurable (ceW (X := ℝ)) := by
  change Measurable (fun x : ℝ => ceW x)
  simp only [ceW,← total_inside,← total_outside]
  exact (measurable_const.mul (total_meas .inside)).add
    (measurable_const.mul (total_meas .outside))


def spike (a p : ℝ) := (√|a - p|)⁻¹

theorem spike_eq {a p : ℝ} (hp : p ≤ a) :
    spike a p = (a - p) ^ (-(1 : ℝ) / 2) := by
  rw [spike,abs_of_nonneg (sub_nonneg.mpr hp),neg_div,Real.rpow_neg (sub_nonneg.mpr hp),
    ← Real.sqrt_eq_rpow]

theorem spike_rev (a p : ℝ) : spike a p = spike p a := by
  unfold spike
  rw [abs_sub_comm]

theorem spike_int {a : ℝ} (ha : a ∈ Set.Icc (-2 : ℝ) 2) :
    IntegrableOn (spike a) (Set.Icc (-2 : ℝ) 2) := by
  have he : (-1 : ℝ) < -1 / 2 := by norm_num
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := a - (-2)) (b := 0) he).comp_sub_left a
  have h2 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 - a) he).comp_add_right (-a)
  rw [sub_sub_cancel,sub_zero,intervalIntegrable_iff_integrableOn_Icc_of_le ha.1] at h1
  rw [zero_sub,neg_neg,sub_neg_eq_add,sub_add_cancel,
    intervalIntegrable_iff_integrableOn_Icc_of_le ha.2] at h2
  have hl : IntegrableOn (spike a) (Set.Icc (-2 : ℝ) a) :=
    h1.congr_fun (fun _ hp => (spike_eq hp.2).symm) measurableSet_Icc
  have hr : IntegrableOn (spike a) (Set.Icc a 2) := by
    apply h2.congr_fun _ measurableSet_Icc
    intro x hx
    rw [spike_rev,spike_eq hx.1,sub_eq_add_neg]
  rw [← Set.Icc_union_Icc_eq_Icc ha.1 ha.2]
  exact hl.union hr

def singular (p : ℝ) :=
  (Set.Icc (-2 : ℝ) 2).indicator (fun p => 1 + spike 1 p + spike (-1) p) p

def majorant (x p : ℝ) :=
  singular p + (Set.Icc (-1-x) (1-x)).indicator (fun _ => (1 : ℝ)) p

theorem singular_int : Integrable singular := by
  unfold singular
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact ((integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (-2 : ℝ) 2)
    (μ := volume) (by finiteness)).add (spike_int (by constructor <;> norm_num :
      (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 2))).add (spike_int (by constructor <;> norm_num))

theorem interval_int (x : ℝ) :
    Integrable ((Set.Icc (-1-x) (1-x)).indicator (fun _ => (1 : ℝ))) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const

theorem majorant_int (x : ℝ) : Integrable (majorant x) :=
  singular_int.add (interval_int x)

theorem majorant_total (x : ℝ) :
    (∫ p, majorant x p) = (∫ p, singular p) + 2 := by
  unfold majorant
  rw [integral_add singular_int (interval_int x),integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc,smul_eq_mul,mul_one,
    show 1 - x - (-1 - x) = 2 by ring,max_eq_left (by norm_num)]


theorem spike_nonneg (a p : ℝ) : 0 ≤ spike a p := by unfold spike; positivity

theorem spike_le {a p : ℝ} (hp : 1 ≤ |a-p|) : spike a p ≤ 1 := by
  have h : 1 ≤ √|a-p| := by simpa using Real.sqrt_le_sqrt hp
  exact inv_le_one_of_one_le₀ h

theorem inv_factor (p : ℝ) :
    (√|1 - p ^ 2|)⁻¹ = spike 1 p * spike (-1) p := by
  unfold spike
  rw [show 1 - p ^ 2 = (1-p) * (1+p) by ring, abs_mul,sqrt_mul (abs_nonneg _),
    show -1 - p = -(1 + p) by ring, abs_neg, mul_inv]
  
theorem spike_sum (p : ℝ) : (√|1 - p ^ 2|)⁻¹ ≤ spike 1 p + spike (-1) p := by
  rw [inv_factor]
  rcases le_total 0 p with h|h
  · have hs := spike_le (show 1 ≤ |-1 - p| by linarith [neg_le_abs (-1-p)])
    exact (mul_le_of_le_one_right (spike_nonneg _ _) hs).trans
      (le_add_of_nonneg_right (spike_nonneg _ _))
  have hs := spike_le (show 1 ≤ |1 - p| by linarith [le_abs_self (1-p)])
  exact (mul_le_of_le_one_left (spike_nonneg _ _) hs).trans
    (le_add_of_nonneg_left (spike_nonneg _ _))

theorem radical_le {a : ℝ} (ha : a ≤ 1) : √a ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩

theorem diff_le {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : diff a b ≤ (√|a|)⁻¹ := by
  have h1 := radical_le ha
  have h2 := radical_le hb
  have h : (√b - √a) ^ 2 ≤ 1 := by
    nlinarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
  rw [diff, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) h

theorem value_le {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (m : Part) :
    value m a b ≤ 1 + (√|a|)⁻¹ := by
  have hi : 0 ≤ (√|a|)⁻¹ := by positivity
  have hd := diff_le ha hb
  cases m <;> simp only [value] <;> try split
  all_goals linarith [radical_le ha]

theorem outer_le {a b : ℝ} (ha : a ≤ -1) (hb : b ≤ 1) (m : Part) :
    value m a b ≤ 1 := by
  have ha' : a ≤ 1 := by linarith
  have h1 := Real.sqrt_le_sqrt (show 1 ≤ |a| by linarith [neg_le_abs a])
  rw [Real.sqrt_one] at h1
  have hd := (diff_le ha' hb).trans (inv_le_one_of_one_le₀ h1)
  cases m <;> simp only [value] <;> try split
  all_goals linarith [radical_le ha']

theorem dominated (m : Part) (x p : ℝ) : kernel m x p ≤ majorant x p := by
  simp only [kernel,majorant,singular,Real.norm_eq_abs,sq_abs]
  have hp : 1 - p ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hx : 1 - (p+x) ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  by_cases h : p ∈ Set.Icc (-2 : ℝ) 2
  · rw [Set.indicator_of_mem h]
    have hh : 0 ≤ (Set.Icc (-1-x) (1-x)).indicator (fun _ => (1 : ℝ)) p :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    linarith only [value_le hp hx m,spike_sum p,hh]
  rw [Set.indicator_of_notMem h,zero_add]
  have h1 : 1 - p ^ 2 ≤ -1 := by
    simp only [Set.mem_Icc,not_and] at h
    rcases le_total (-2) p with h'|h'
    · nlinarith [h h']
    nlinarith
  by_cases h2 : p ∈ Set.Icc (-1-x) (1-x)
  · rw [Set.indicator_of_mem h2]
    exact outer_le h1 hx m
  rw [Set.indicator_of_notMem h2]
  apply le_of_eq
  apply value_zero m (by linarith)
  simp only [Set.mem_Icc,not_and] at h2
  rcases le_total (-1-x) p with h'|h'
  · nlinarith [h2 h']
  nlinarith


theorem line_integrable (m : Part) (x : ℝ) : Integrable (kernel m x) := by
  apply (majorant_int x).mono' (kernel_meas_at m x).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _ _)]
  exact dominated m x p

def bound := (∫ p, singular p) + 2

theorem total_nonneg (m : Part) (x : ℝ) : 0 ≤ total m x :=
  integral_nonneg fun _ => kernel_nonneg _ _ _

theorem total_le (m : Part) (x : ℝ) : total m x ≤ bound :=
  (integral_mono (line_integrable m x) (majorant_int x) (dominated m x)).trans_eq
    (majorant_total x)



end ChordAverage
end Drum
end
