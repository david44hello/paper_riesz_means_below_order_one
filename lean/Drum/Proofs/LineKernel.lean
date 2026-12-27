-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ChordAverageLine

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

set_option autoImplicit false

/-!
Section 5, one-dimensional integral bounds.

The indicator kernels and their integrability are from ChordAverageLine.
For each use of the fundamental theorem the primitive is continuous up to
the endpoints and the derivative is needed only on the open interval.
-/

namespace LineKernel
open ChordAverage

variable {x p t : ℝ}

/-! Section 5, the exterior of the chord.  The depth from the outer
endpoint is `t = -1 - p`.  We retain the zero value at t = 0 used by ceI. -/

theorem exterior_formula (x p : ℝ) :
    kernel .outside x p =
      if 1 - p ^ 2 < 0 then (√(1 - (p + x) ^ 2)) ^ 2 / √(p ^ 2 - 1) else 0 := by
  simp only [kernel, value, diff, Real.norm_eq_abs, sq_abs]
  split
  · rename_i h
    rw [Real.sqrt_eq_zero_of_nonpos h.le, sub_zero, abs_of_neg h, neg_sub]
  · rfl

theorem exterior_zero (h : 1 - (p + x) ^ 2 ≤ 0) : kernel .outside x p = 0 := by
  simp [exterior_formula, Real.sqrt_eq_zero_of_nonpos h]

theorem exterior_support (hx : 0 ≤ x) (ht : t ∉ Ioc 0 x) :
    kernel .outside x (-1 - t) = 0 := by
  rcases le_or_gt t 0 with h | h
  · by_cases h' : -2 ≤ t
    · rw [exterior_formula, ite_eq_right (by nlinarith)]
    apply exterior_zero
    nlinarith
  apply exterior_zero
  have : x < t := lt_of_not_ge (fun ht' => ht ⟨h, ht'⟩)
  nlinarith

def major (x t : ℝ) := (x - t) * (2 - x + t) / √(2 * t)

theorem exterior_le (hx' : x ≤ 2) (ht : t ∈ Icc 0 x) :
    kernel .outside x (-1 - t) ≤ major x t := by
  obtain ⟨ht, htx⟩ := ht
  rcases ht.eq_or_lt with rfl | ht
  · simp [major, exterior_formula]
  have h : 0 ≤ (x - t) * (2 - x + t) :=
    mul_nonneg (by linarith) (by linarith)
  rw [exterior_formula, ite_eq_left (by nlinarith),
    show 1 - (-1 - t + x) ^ 2 = (x - t) * (2 - x + t) by ring, Real.sq_sqrt h,
    show (-1 - t) ^ 2 - 1 = 2 * t + t ^ 2 by ring]
  exact div_le_div_of_nonneg_left h (by positivity)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem major_int (hx : 0 ≤ x) (hx' : x ≤ 2) :
    IntervalIntegrable (major x) volume 0 x := by
  have h : IntervalIntegrable (spike 0) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (spike_int (by constructor <;> norm_num : (0 : ℝ) ∈ Icc (-2) 2)).mono_set
      (Icc_subset_Icc (by norm_num) hx')
  have hg : Continuous (fun t : ℝ => (x - t) * (2 - x + t) / √2) := by fun_prop
  have hi := h.mul_continuousOn hg.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx] at hi ⊢
  apply hi.congr_fun _ measurableSet_Icc
  intro t ht
  simp only [major, spike, zero_sub, abs_neg, abs_of_nonneg ht.1,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_inv]
  ring

def outerPrimitive (x t : ℝ) :=
  √(2 * t) * (x * (2 - x) + (2 * x - 2) / 3 * t - t ^ 2 / 5)

theorem outer_deriv (x : ℝ) (ht : 0 < t) :
    HasDerivAt (outerPrimitive x) (major x t) t := by
  have h : 0 < 2 * t := by positivity
  have hs : 0 < √(2 * t) := sqrt_pos.mpr h
  have hd := ((hasDerivAt_id' t).const_mul 2).sqrt h.ne'
  have hp := (((hasDerivAt_id' t).const_mul ((2 * x - 2) / 3)).const_add
    (x * (2 - x))).sub (((hasDerivAt_id' t).pow 2).div_const 5)
  unfold outerPrimitive major
  convert hd.mul hp using 1
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ t * 2)]
  ring

theorem major_integral (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∫ t in (0 : ℝ)..x, major x t) = cePoly x := by
  have hc : Continuous (outerPrimitive x) := by unfold outerPrimitive; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hc.continuousOn
    (fun _ ht => outer_deriv x ht.1) (major_int hx hx')]
  simp only [outerPrimitive, cePoly, mul_zero, sqrt_zero, zero_mul, sub_zero,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem exterior_short (hx : 0 ≤ x) (hx' : x ≤ 2) : cePlus x ≤ cePoly x := by
  rw [← total_outside, total, ← integral_sub_left_eq_self _ volume (-1),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 x)
      (fun _ ht => exterior_support hx ht),
    ← intervalIntegral.integral_of_le hx, ← major_integral hx hx']
  exact intervalIntegral.integral_mono_on hx
    ((line_integrable .outside x).comp_sub_left _).intervalIntegrable (major_int hx hx')
    (fun _ ht => exterior_le hx' ht)

/-- Keep the translated point p + 2 fixed.  On the support of its height,
the original point moves farther outside the chord as x increases from two. -/
theorem exterior_decreasing (hx : 2 ≤ x) (p : ℝ) :
    kernel .outside x (p + (2 - x)) ≤ kernel .outside (2 : ℝ) p := by
  have he : p + (2 - x) + x = p + 2 := by ring
  by_cases h : 1 - (p + 2) ^ 2 ≤ 0
  · rw [exterior_zero (by rw [he]; exact h), exterior_zero h]
  have hp : p < -1 := by nlinarith
  have hq : p + (2 - x) ≤ p := by linarith
  have h1 : 0 < p ^ 2 - 1 := by nlinarith
  have h2 : p ^ 2 - 1 ≤ (p + (2 - x)) ^ 2 - 1 := by nlinarith
  rw [exterior_formula, exterior_formula, he, ite_eq_left (by linarith), ite_eq_left (by linarith)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sqrt_pos.mpr h1) (sqrt_le_sqrt h2)

theorem exterior_long (hx : 2 ≤ x) : cePlus x ≤ cePlus (2 : ℝ) := by
  rw [← total_outside, ← total_outside, total, total,
    ← integral_add_right_eq_self _ (2 - x)]
  exact integral_mono ((line_integrable .outside x).comp_add_right _)
    (line_integrable .outside (2 : ℝ)) (exterior_decreasing hx)

theorem exterior_bound (hx : 0 ≤ x) : cePlus x ≤ cePoly (min x 2) := by
  rcases le_total x 2 with h | h
  · rw [min_eq_left h]
    exact exterior_short hx h
  rw [min_eq_right h]
  exact (exterior_long h).trans (exterior_short (by norm_num) le_rfl)

/-! Section 5, the interior of the chord.  The area primitive is
normalized at -1.  We use derivatives only in the open intervals. -/

def height (p : ℝ) := √(1 - p ^ 2)

def area (p : ℝ) := (p * height p + (π - arccos p)) / 2

theorem height_cont : Continuous height := by unfold height; fun_prop

theorem area_cont : Continuous area :=
  ((continuous_id.mul height_cont).add
    (continuous_const.sub Real.continuous_arccos)).div_const _

theorem height_pos (hp : p ∈ Ioo (-1 : ℝ) 1) : 0 < height p := by
  exact Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])

theorem height_sq (hp : p ∈ Ioo (-1 : ℝ) 1) : height p ^ 2 = 1 - p ^ 2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (height_pos hp)).le

theorem height_deriv (hp : p ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt height (-p / height p) p := by
  have h := Real.sqrt_pos.mp (height_pos hp)
  unfold height
  convert (((hasDerivAt_id' p).pow 2).const_sub 1).sqrt h.ne' using 1
  simp only [Pi.pow_apply]
  ring

theorem angle_deriv (hp : p ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arccos (-(1 / height p)) p :=
  Real.hasDerivAt_arccos hp.1.ne' hp.2.ne

theorem area_deriv (hp : p ∈ Ioo (-1 : ℝ) 1) : HasDerivAt area (height p) p := by
  have h := height_pos hp
  unfold area
  convert (((hasDerivAt_id' p).mul (height_deriv hp)).add
    ((angle_deriv hp).const_sub π)).div_const 2 using 1
  field_simp
  linear_combination height_sq hp

theorem height_neg (p : ℝ) : height (-p) = height p := by simp [height]

theorem area_neg (p : ℝ) : area (-p) = π / 2 - area p := by
  rw [area, height_neg, Real.arccos_neg, area]
  ring

theorem height_one : height 1 = 0 := by simp [height]

theorem area_one : area 1 = π / 2 := by simp [area, height_one]

theorem area_neg_one : area (-1) = 0 := by rw [area_neg, area_one, sub_self]

theorem interior_formula (x : ℝ) (hp : p ∈ Ioo (-1 : ℝ) 1) :
    kernel .inside x p = (height (p + x) - height p) ^ 2 / height p := by
  have h := Real.sqrt_pos.mp (height_pos hp)
  simp only [kernel, value, diff, Real.norm_eq_abs, sq_abs, ite_eq_left h,
    abs_of_pos h, height]

theorem interior_support (x : ℝ) (hp : p ∉ Ioc (-1 : ℝ) 1) : kernel .inside x p = 0 := by
  have h : ¬0 < 1 - p ^ 2 := by
    intro hh
    exact hp ⟨by nlinarith, by nlinarith⟩
  simp only [kernel, value, Real.norm_eq_abs, sq_abs, ite_eq_right h]

theorem interior_integral (x : ℝ) :
    ceMinus x = ∫ p in (-1 : ℝ)..1, kernel .inside x p := by
  rw [← total_inside, total, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hp =>
    interior_support x hp)).symm

theorem nonoverlap (hp : p ∈ Ioo (-1 : ℝ) 1) (hx : 1 ≤ p + x) :
    kernel .inside x p = height p := by
  have hh : height (p + x) = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  rw [interior_formula x hp, hh, zero_sub, neg_sq, sq, mul_div_cancel_right₀ _ (height_pos hp).ne']

def overlapPrimitive (x p : ℝ) :=
  2 * area p - 2 * area (p + x) + (2 * x) * height p + x ^ 2 * arccos p

theorem overlap_cont (x : ℝ) : Continuous (overlapPrimitive x) := by
  unfold overlapPrimitive
  have ha := area_cont
  have hh := height_cont
  have hac := Real.continuous_arccos
  fun_prop

theorem overlap_deriv (hx : 0 ≤ x) (hp : p ∈ Ioo (-1 : ℝ) (1 - x)) :
    HasDerivAt (overlapPrimitive x) (kernel .inside x p) p := by
  obtain ⟨hp1, hp2⟩ := hp
  have h : p ∈ Ioo (-1 : ℝ) 1 := ⟨hp1, by linarith⟩
  have h' : p + x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hh := height_pos h
  have hd := (area_deriv h').comp p ((hasDerivAt_id' p).add_const x)
  rw [interior_formula x h]
  unfold overlapPrimitive
  convert ((((area_deriv h).const_mul 2).sub (hd.const_mul 2)).add
    ((height_deriv h).const_mul (2 * x))).add ((angle_deriv h).const_mul (x ^ 2)) using 1
  · funext t
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  field_simp
  linear_combination height_sq h' - height_sq h

theorem interior_tail {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hx : 1 ≤ a + x) :
    (∫ p in a..1, kernel .inside x p) = area 1 - area a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha' area_cont.continuousOn _
    (line_integrable .inside x).intervalIntegrable
  intro p hp
  have h : p ∈ Ioo (-1 : ℝ) 1 := ⟨ha.trans_lt hp.1, hp.2⟩
  rw [nonoverlap h (by linarith [hp.1])]
  exact area_deriv h

theorem interior_long (hx : 2 ≤ x) : ceMinus x = π / 2 := by
  rw [interior_integral, interior_tail le_rfl (by norm_num) (by linarith),
    area_one, area_neg_one, sub_zero]

theorem overlap_integral (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∫ p in (-1 : ℝ)..(1 - x), kernel .inside x p) =
      2 * x * height (x - 1) - x ^ 2 * arccos (x - 1) := by
  have h : -1 ≤ 1 - x := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    (overlap_cont x).continuousOn (fun _ hp => overlap_deriv hx hp)
    (line_integrable .inside x).intervalIntegrable]
  unfold overlapPrimitive
  rw [sub_add_cancel, show -1 + x = x - 1 by ring, area_neg_one, area_one,
    show 1 - x = -(x - 1) by ring, area_neg, height_neg, height_neg, height_one,
    Real.arccos_neg, Real.arccos_neg, Real.arccos_one]
  ring

def innerValue (x : ℝ) := area (x - 1) + 2 * x * height (x - 1) - x ^ 2 * arccos (x - 1)

/-- The overlap contributes the two explicit terms from overlap_integral.
Reflection gives `area (x - 1)` for the remaining cap. -/
theorem interior_short (hx : 0 ≤ x) (hx' : x ≤ 2) : ceMinus x = innerValue x := by
  have ha : -1 ≤ 1 - x := by linarith
  have ha' : 1 - x ≤ 1 := by linarith
  have hi := line_integrable .inside x
  rw [interior_integral, ← intervalIntegral.integral_add_adjacent_intervals
    (b := 1 - x) hi.intervalIntegrable hi.intervalIntegrable,
    overlap_integral hx hx', interior_tail ha ha' (by linarith),
    show 1 - x = -(x - 1) by ring, area_neg, area_one, innerValue]
  ring

/-! For the global bound we prove the half-angle inequality by
differentiating arccos (t - 1) - 2 * height (t - 1) / t on (0, 2).
This avoids evaluating a tangent at the endpoint. -/

theorem shifted (ht : t ∈ Ioo (0 : ℝ) 2) : t - 1 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem shifted_angle (ht : t ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun t => arccos (t - 1)) (-(1 / height (t - 1))) t := by
  simpa only [Function.comp_def, mul_one] using
    (angle_deriv (shifted ht)).comp t ((hasDerivAt_id' t).sub_const 1)

theorem shifted_height (ht : t ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun t => height (t - 1)) (-(t - 1) / height (t - 1)) t := by
  simpa only [Function.comp_def, mul_one] using
    (height_deriv (shifted ht)).comp t ((hasDerivAt_id' t).sub_const 1)

theorem shifted_area (ht : t ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun t => area (t - 1)) (height (t - 1)) t := by
  simpa only [Function.comp_def, mul_one] using
    (area_deriv (shifted ht)).comp t ((hasDerivAt_id' t).sub_const 1)

def angleDiff (t : ℝ) := arccos (t - 1) - 2 * height (t - 1) / t

theorem angleDiff_deriv (ht : t ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt angleDiff (height (t - 1) / t ^ 2) t := by
  have hp := height_pos (shifted ht)
  have ht0 := ht.1
  unfold angleDiff
  convert (shifted_angle ht).sub (((shifted_height ht).const_mul 2).div
    (hasDerivAt_id' t) ht0.ne') using 1
  field_simp
  nlinarith only [height_sq (shifted ht)]

theorem angle_bound (hx : x ∈ Ioo (0 : ℝ) 2) :
    x * arccos (x - 1) ≤ 2 * height (x - 1) := by
  have hc : ContinuousOn angleDiff (Icc x 2) := by
    apply ContinuousOn.sub (Real.continuous_arccos.comp
      (continuous_id.sub continuous_const)).continuousOn
    exact (continuous_const.mul (height_cont.comp
      (continuous_id.sub continuous_const))).continuousOn.div
      continuous_id.continuousOn (fun _ ht => (hx.1.trans_le ht.1).ne')
  have hm : MonotoneOn angleDiff (Icc x 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => height (t - 1) / t ^ 2) (convex_Icc _ _) hc ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (angleDiff_deriv ⟨hx.1.trans ht.1, ht.2⟩).hasDerivWithinAt
    intro t _
    exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg t)
  have h := hm ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2.le
  have he : angleDiff 2 = 0 := by norm_num [angleDiff, height_one]
  rw [he, angleDiff, sub_nonpos, le_div_iff₀ hx.1, mul_comm] at h
  exact h

theorem inner_deriv (ht : t ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt innerValue (4 * height (t - 1) - 2 * t * arccos (t - 1)) t := by
  have hp := height_pos (shifted ht)
  have dt := hasDerivAt_id' t
  unfold innerValue
  convert ((shifted_area ht).add ((dt.const_mul 2).mul (shifted_height ht))).sub
    ((dt.pow 2).mul (shifted_angle ht)) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  nlinarith only [height_sq (shifted ht)]

theorem inner_mono : MonotoneOn innerValue (Icc 0 2) := by
  have hc : Continuous innerValue := by
    unfold innerValue
    have ha := area_cont
    have hh := height_cont
    have hac := Real.continuous_arccos
    fun_prop
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => 4 * height (t - 1) - 2 * t * arccos (t - 1)) (convex_Icc _ _)
    hc.continuousOn ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (inner_deriv ht).hasDerivWithinAt
  intro t ht
  rw [interior_Icc] at ht
  nlinarith only [angle_bound ht]

theorem interior_bound (hx : 0 ≤ x) : ceMinus x ≤ π / 2 := by
  rcases le_total x 2 with h | h
  · rw [interior_short hx h, ← interior_long (x := 2) le_rfl,
      interior_short (by norm_num) le_rfl]
    exact inner_mono ⟨hx, h⟩ ⟨by norm_num, le_rfl⟩ h
  exact (interior_long h).le

/-! The sharper small-displacement estimate uses the area of the
spherical cap and the linear upper bound for the square root. -/

theorem cap_bound (hx : 0 ≤ x) (hx' : x ≤ 2) :
    area (x - 1) ≤ 2 * √2 / 3 * (x * √x) := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    simp [area_neg_one]
  have hc : Continuous (fun t : ℝ => height (t - 1)) :=
    height_cont.comp (continuous_id.sub continuous_const)
  have hg : Continuous (fun t : ℝ => √2 * √t) := by fun_prop
  have ha : Continuous (fun t : ℝ => area (t - 1)) :=
    area_cont.comp (continuous_id.sub continuous_const)
  have he : (∫ t in (0 : ℝ)..x, height (t - 1)) = area (x - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le ha.continuousOn
      (fun _ ht => shifted_area ⟨ht.1, ht.2.trans_le hx'⟩) (hc.intervalIntegrable _ _),
      zero_sub, area_neg_one, sub_zero]
  have hle (t : ℝ) (_ : t ∈ Icc 0 x) : height (t - 1) ≤ √2 * √t := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg t])
  rw [← he]
  refine (intervalIntegral.integral_mono_on hp.le
    (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hle).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
    Real.zero_rpow (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0),
    Real.rpow_add hp, Real.rpow_one]
  ring

theorem interior_small (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ceMinus x ≤ (8 * √2 / 3 - (√2 / 2 + π / 2) * x) * (x * √x) := by
  have ht : √(2 - x) ≤ √2 * (1 - x / 4) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (by linarith), ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [sq_nonneg x]
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * x * √x by positivity)
  have ha : π / 2 ≤ arccos (x - 1) := by
    rw [← Real.arccos_zero]
    exact Real.antitone_arccos (sub_nonpos.mpr hx')
  have hs : √x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hx'⟩
  have hq : π / 2 * √x ≤ arccos (x - 1) :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ π / 2) hs).trans ha
  have hx2 : x ≤ 2 := by linarith
  have he : height (x - 1) = √x * √(2 - x) := by
    rw [height, show 1 - (x - 1) ^ 2 = x * (2 - x) by ring, Real.sqrt_mul hx]
  rw [interior_short hx hx2, innerValue, he]
  linear_combination cap_bound hx hx2 + hh + mul_le_mul_of_nonneg_left hq (sq_nonneg x)

end LineKernel

/-- Section 5, the three one-dimensional bounds for the chord kernels. -/
theorem countLine_proof : CountLineInput := by
  intro x hx
  exact ⟨LineKernel.interior_bound hx, LineKernel.interior_small hx, LineKernel.exterior_bound hx⟩

end Drum
