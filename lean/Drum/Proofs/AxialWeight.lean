-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

def radial (p : Euc d) := (√|1 - ‖p‖^2|)⁻¹
def diff (z p : Euc d) := (√(1 - ‖p+z‖^2) - √(1 - ‖p‖^2))^2 * radial p

theorem radial_nn (p : Euc d) : 0 ≤ radial p := by unfold radial; positivity
theorem diff_nn (z p : Euc d) : 0 ≤ diff z p := mul_nonneg (sq_nonneg _) (radial_nn _)
theorem diff_le (z p : Euc d) : diff z p ≤ radial p := by
  have hf (x : Euc d) : √(1-‖x‖^2) ≤ 1 :=
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg ‖x‖]⟩)
  unfold diff
  apply mul_le_of_le_one_left (radial_nn _)
  rw [sq_le_one_iff_abs_le_one,abs_le]
  constructor <;> linarith [hf p,hf (p+z), Real.sqrt_nonneg (1-‖p‖^2),
    Real.sqrt_nonneg (1-‖p+z‖^2)]

theorem diff_zero {z p : Euc d} (hp : 1 ≤ ‖p‖) (hq : 1 ≤ ‖p+z‖) : diff z p = 0 := by
  have hf (x : Euc d) (hx : 1 ≤ ‖x‖) : √(1 - ‖x‖^2) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  simp [diff, hf _ hp, hf _ hq]

theorem radial_le (p : Euc d) : radial p ≤ |‖p‖-1| ^ (-(1:ℝ)/2) := by
  rw [neg_div, Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow]
  by_cases h : ‖p‖ = 1
  · simp [radial,h]
  have hp := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr h))
  unfold radial
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le hp
  · apply Real.sqrt_le_sqrt
    have he : |1 - ‖p‖^2| = |‖p‖-1| * (‖p‖+1) := by
      rw [abs_sub_comm, show ‖p‖^2 - 1 = (‖p‖-1)*(‖p‖+1) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖p‖+1)]
    rw [he]; exact le_mul_of_one_le_right (abs_nonneg _) (by simp)

theorem one_dim (hr : 1 ≤ r) :
    IntegrableOn (fun t : ℝ => |t-1| ^ (-(1:ℝ)/2)) (Icc 0 r) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : 0 ≤ r)]
  have hi (a b : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ (-(1:ℝ)/2)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply IntervalIntegrable.trans (b := (1:ℝ))
  · have h := (hi 1 0).comp_sub_left 1
    rw [sub_self,sub_zero] at h
    refine h.congr ?_
    intro t ht
    have ht' := (Set.uIoc_subset_uIcc ht)
    rw [uIcc_of_le zero_le_one] at ht'
    simp [abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
  · have h := (hi 0 (r-1)).comp_add_right (-1)
    rw [show (0:ℝ)- -1 = 1 by norm_num, show r-1- -1 = r by ring] at h
    refine h.congr ?_
    intro t ht
    have ht' := (Set.uIoc_subset_uIcc ht)
    rw [uIcc_of_le hr] at ht'
    simp [← sub_eq_add_neg,abs_of_nonneg (sub_nonneg.mpr ht'.1)]

def nearSphere (r : ℝ) (p : Euc d) :=
  (Icc 0 r).indicator (fun t => |t-1| ^ (-(1:ℝ)/2)) ‖p‖

theorem near_int (hd : 1 ≤ d) (hr : 1 ≤ r) : Integrable (nearSphere r : Euc d → ℝ) := by
  have : NeZero d := ⟨by omega⟩
  unfold nearSphere
  rw [integrable_fun_norm_addHaar (volume : Measure (Euc d))]
  simp only [smul_eq_mul,finrank_euclideanSpace_fin]
  have hi := (one_dim hr).mul_continuousOn
    (show ContinuousOn (fun y : ℝ => y ^ (d-1)) (Icc 0 r) by fun_prop) isCompact_Icc
  apply (hi.integrable_indicator measurableSet_Icc).integrableOn.congr_fun _ measurableSet_Ioi
  intro x _
  by_cases hx : x ∈ Icc 0 r <;> simp [hx,mul_comm]

theorem near_nn (p : Euc d) (r : ℝ) : 0 ≤ nearSphere r p := by
  unfold nearSphere; apply indicator_nonneg; intro x _; positivity

theorem near_le {z p : Euc d} (hp : ‖p‖ ≤ r) : diff z p ≤ nearSphere r p := by
  rw [nearSphere,indicator_of_mem (show ‖p‖ ∈ Icc 0 r from ⟨norm_nonneg _,hp⟩)]
  exact (diff_le _ _).trans (radial_le p)

theorem ceI_eq (z : Euc d) (s : Set (Euc d)) : ceI z s = ∫ p in s, diff z p := by
  simp only [ceI, diff, radial,div_eq_mul_inv]

theorem ceI_cont (hd : 1 ≤ d) (s : Set (Euc d)) :
    Continuous (fun z : Euc d => ceI z s) := by
  simp_rw [ceI_eq]
  rw [continuous_iff_continuousAt]
  intro z
  let R := ‖z‖ + 2
  have hi : Integrable (nearSphere R : Euc d → ℝ) (volume.restrict s) :=
    (near_int hd (by unfold R; linarith [norm_nonneg z])).integrableOn
  refine continuousAt_of_dominated (F := diff) ?_ ?_ hi ?_
  · refine Eventually.of_forall fun y => ?_
    unfold diff radial
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with y hy
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (diff_nn _ _)]
    by_cases hp : ‖p‖ ≤ R
    · exact near_le hp
    · have hy' : ‖y-z‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hy
      have hj : ‖y‖ ≤ ‖y-z‖+‖z‖ := by simpa using norm_add_le (y-z) z
      have hk : ‖p‖ ≤ ‖p+y‖+‖y‖ := by simpa using norm_sub_le (p+y) y
      unfold R at hp
      rw [diff_zero (by linarith [norm_nonneg z] : 1 ≤ ‖p‖) (by linarith)]
      exact near_nn p R
  · exact ae_of_all _ fun p => by unfold diff; fun_prop

def major (z p : Euc d) :=
  nearSphere 2 p + (Metric.ball (-z) 1).indicator (fun _ => (1:ℝ)) p

theorem majorizes (z p : Euc d) : diff z p ≤ major z p := by
  unfold major
  by_cases h : ‖p‖ ≤ 2
  · exact (near_le h).trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _))
  refine le_add_of_nonneg_of_le (near_nn _ _) ?_
  by_cases h' : ‖p+z‖ < 1
  · rw [indicator_of_mem (by simpa [Metric.mem_ball,dist_eq_norm] using h' :
      p ∈ Metric.ball (-z) 1)]
    refine (diff_le _ _).trans ?_
    have hq : 1 ≤ √|1 - ‖p‖^2| := by
      apply Real.le_sqrt (by norm_num) (abs_nonneg _) |>.mpr
      nlinarith [neg_le_abs (1-‖p‖^2)]
    exact inv_le_one_of_one_le₀ hq
  · rw [diff_zero (by linarith : 1 ≤ ‖p‖) (not_lt.mp h')]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

def cap (d : ℕ) := (∫ p : Euc d, nearSphere 2 p) + unitBallVol d

theorem major_int (hd : 1 ≤ d) (z : Euc d) :
    Integrable (major z) ∧ (∫ p, major z p) = cap d := by
  have : NeZero d := ⟨by omega⟩
  have hi : Integrable (nearSphere 2 : Euc d → ℝ) := near_int hd (by norm_num)
  have hb : Integrable ((Metric.ball (-z) 1).indicator fun _ => (1:ℝ)) :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne).integrable_indicator
      measurableSet_ball
  refine ⟨hi.add hb,?_⟩
  unfold major cap unitBallVol
  rw [integral_add hi hb,integral_indicator measurableSet_ball,setIntegral_const,Measure.real,
    Measure.addHaar_ball volume (-z) zero_le_one]
  simp
theorem ceI_bounds (hd : 1 ≤ d) (z : Euc d) (s : Set (Euc d)) :
    0 ≤ ceI z s ∧ ceI z s ≤ cap d := by
  rw [ceI_eq]
  obtain ⟨hi,he⟩ := major_int hd z
  have hp : ∀ x, 0 ≤ major z x := fun x => (diff_nn z x).trans (majorizes z x)
  refine ⟨integral_nonneg (diff_nn z), ?_⟩
  rw [← he]
  refine le_trans ?_ (setIntegral_le_integral (s := s) hi (ae_of_all _ hp))
  exact integral_mono_of_nonneg (ae_of_all _ (diff_nn z)) hi.integrableOn
    (ae_of_all _ (majorizes z))

theorem ceW_cont (hd : 1 ≤ d) : Continuous (ceW : Euc d → ℝ) :=
  (continuous_const.mul (ceI_cont hd _)).add (continuous_const.mul (ceI_cont hd _))

def J (m : ℕ) := ∫ p : Euc m, √(1 - ‖p‖^2)
def wmax (d : ℕ) := (3 * cap (d-1) + 9 * π / 8 * cap (d-1)) / J (d-1)

theorem weight_bound (hd : 2 ≤ d) (x : ℝ) :
    0 ≤ ceWeight d x ∧ ceWeight d x ≤ wmax d := by
  have h : 1 ≤ d-1 := by omega
  have hj : 0 ≤ J (d-1) := integral_nonneg fun _ => Real.sqrt_nonneg _
  unfold ceWeight
  generalize (if h : 0 < d - 1 then EuclideanSpace.single ⟨0, h⟩ x else (0 : Euc (d-1))) = z
  have hm : 0 ≤ ceMinus z ∧ ceMinus z ≤ cap (d-1) := ceI_bounds h z _
  have hp : 0 ≤ cePlus z ∧ cePlus z ≤ cap (d-1) := ceI_bounds h z _
  change 0 ≤ ceW z / J (d-1) ∧ ceW z / J (d-1) ≤ _
  unfold ceW wmax
  exact ⟨div_nonneg (add_nonneg (by exact mul_nonneg (by norm_num) hm.1)
    (mul_nonneg (by positivity) hp.1)) hj, div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hm.2 (by norm_num))
      (mul_le_mul_of_nonneg_left hp.2 (by positivity))) hj⟩

theorem weight_cont (hd : 2 ≤ d) : Continuous (ceWeight d) := by
  have hd' : 0 < d-1 := by omega
  let i : Fin (d-1) := ⟨0,hd'⟩
  have h : Continuous (fun x : ℝ => (EuclideanSpace.single i x : Euc (d-1))) := by
    have he : (fun x : ℝ => (EuclideanSpace.single i x : Euc (d-1))) =
        fun x : ℝ => x • (EuclideanSpace.single i (1:ℝ) : Euc (d-1)) := by
      funext x; ext j; by_cases hij : j = i <;> simp [hij]
    rw [he]; fun_prop
  unfold ceWeight
  simp only [dif_pos hd']
  exact ((ceW_cont hd').comp h).div_const _

end Axial
end Drum
end
