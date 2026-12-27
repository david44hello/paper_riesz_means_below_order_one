-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfilePolar

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! From the integrated normal derivative to the radial translation test. -/

def overlap (U : Set (Euc d)) (v : Euc d → ℝ) (z : Euc d) :=
  ∫ x in U, v (x-z)

def error (U : Set (Euc d)) (v : Euc d → ℝ) :=
  ∫ x, |v x - ind U x|

variable {U : Set (Euc d)} {v : Euc d → ℝ}

theorem error_nonneg (U : Set (Euc d)) (v : Euc d → ℝ) : 0 ≤ error U v :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem ind_int (hU : IsFiniteVolOpen U) : Integrable (ind U) :=
  (integrableOn_const hU.2.2.ne).integrable_indicator hU.1.measurableSet

theorem overlap_error (hU : IsFiniteVolOpen U) (hv : Trial v) (z : Euc d) :
    |overlap U v z - overlap U (ind U) z| ≤ error U v := by
  have hi := hv.int.sub (ind_int hU)
  have hj : Integrable (fun x => |v (x-z) - ind U (x-z)|) := hi.abs.comp_sub_right z
  unfold overlap
  rw [← integral_sub (hv.int.comp_sub_right z).integrableOn
    ((ind_int hU).comp_sub_right z).integrableOn]
  refine abs_integral_le_integral_abs.trans ((setIntegral_le_integral hj
    (Eventually.of_forall fun _ => abs_nonneg _)).trans_eq ?_)
  exact integral_sub_right_eq_self (fun x => |v x - ind U x|) z

theorem trans_vol (U : Set (Euc d)) (z : Euc d) :
    volume (translateSet U z) = volume U := by
  change volume ((fun x => x-z) ⁻¹' U) = _
  simp_rw [sub_eq_add_neg]
  exact measure_preimage_add_right _ _ _

theorem gap_overlap (hU : IsFiniteVolOpen U) (z : Euc d) :
    shiftGap U z = 2 * (vol U - overlap U (ind U) z) := by
  let V := translateSet U z
  have hm : MeasurableSet V :=
    hU.1.measurableSet.preimage (show Measurable (fun x : Euc d => x-z) by fun_prop)
  have hv : volume V < ⊤ := by rw [show V = translateSet U z by rfl, trans_vol]; exact hU.2.2
  have he : overlap U (ind U) z = vol (U ∩ V) := by
    have h : (fun x => ind U (x-z)) = V.indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hx : x-z ∈ U
      · simp [ind,hx,show x ∈ V from hx]
      · simp [ind,hx,show x ∉ V from hx]
    unfold overlap
    rw [h, setIntegral_indicator hm]
    simp [vol, Measure.real]
  have h1 : vol (U \ V) = vol U - vol (U ∩ V) := by
    have h : U \ V = U \ (U ∩ V) := by ext; simp
    rw [h]
    exact measureReal_sdiff inter_subset_left (hU.1.measurableSet.inter hm) hU.2.2.ne
  have h2 : vol (V \ U) = vol U - vol (U ∩ V) := by
    have h : V \ U = V \ (U ∩ V) := by ext; simp
    rw [h, ← show vol V = vol U from vol_translateSet U z]
    exact measureReal_sdiff inter_subset_right (hU.1.measurableSet.inter hm) hv.ne
  have h3 : vol ((U \ V) ∪ (V \ U)) = vol (U \ V) + vol (V \ U) :=
    measureReal_union (by rw [Set.disjoint_left]; exact fun _ h h' => h.2 h'.1)
      (hm.diff hU.1.measurableSet) (finite_part sdiff_subset hU.2.2).ne
      (finite_part sdiff_subset hv).ne
  change vol ((U \ V) ∪ (V \ U)) = _
  rw [h3,h1,h2,he,two_mul]

theorem weighted_overlap {K : Euc d → ℝ} (hK : Integrable K) (hU : IsFiniteVolOpen U)
    (hm : Measurable v) (hb : ∀ y, |v y| ≤ 1) :
    Integrable (fun z => K z * overlap U v z) ∧
      (∫ z, K z * overlap U v z) = ∫ x in U, ∫ y, K (x-y) * v y := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.2.2⟩
  have hi : Integrable (Function.uncurry fun z x => K z * v (x-z))
      (volume.prod (volume.restrict U)) :=
    integrable_factor (hK.comp_fst _) (hm.comp (measurable_snd.sub measurable_fst))
      (fun _ => hb _)
  have h := hi.integral_prod_left
  simp only [Function.uncurry,integral_const_mul] at h
  refine ⟨h,?_⟩
  unfold overlap
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_sub_left_eq_self (fun y => K (x-y) * v y) volume x]
  simp

theorem weighted_error {K : Euc d → ℝ} (hK : Integrable K) (hU : IsFiniteVolOpen U)
    (hv : Trial v) :
    |(∫ z, K z * overlap U v z) - ∫ z, K z * overlap U (ind U) z| ≤
      (∫ z, |K z|) * error U v := by
  have hi := (weighted_overlap hK hU hv.smooth.continuous.measurable
    (fun x => by rw [abs_of_nonneg (hv.range x).1]; exact (hv.range x).2)).1
  have hj := (weighted_overlap hK hU (ind_meas hU.1)
    (fun x => by rw [abs_of_nonneg (ind_mem U x).1]; exact (ind_mem U x).2)).1
  rw [← integral_sub hi hj,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs
    (hK.abs.mul_const _) ?_)
  intro z
  simp only [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (overlap_error hU hv z) (abs_nonneg _)

theorem weighted_gap {K : Euc d → ℝ} (hK : Integrable K) (hU : IsFiniteVolOpen U) :
    (∫ z, K z * shiftGap U z) =
      2 * ((∫ z, K z) * vol U - ∫ z, K z * overlap U (ind U) z) := by
  have hi := (weighted_overlap hK hU (ind_meas hU.1)
    (fun x => by rw [abs_of_nonneg (ind_mem U x).1]; exact (ind_mem U x).2)).1
  have he (z : Euc d) : K z * shiftGap U z =
      2 * (K z * vol U - K z * overlap U (ind U) z) := by rw [gap_overlap hU]; ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub (hK.mul_const _) hi, integral_mul_const]

end Profile
end Drum
end
