-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-! ## Sharp multiplier estimate (Lemma 3.1)

For x = 2√u, take z = min(2,x) and q = max(2,x). In both regimes the
chord integrand is r(z-r)/x times q - r(z-r)/(q+z-2r). Bounding the
last fraction by an affine function of z-2r gives the two elementary
estimates on the chord. Their common smooth majorant for 1 - chord u is
(4+u)/(4+5u+4u²). This lets us integrate by parts without differentiating
the chord or splitting the beta integral.

For optimality it suffices to know chord u ≤ u and the exact first
inverse moment of the beta weight. -/

namespace MultiplierProof

/-! The chord estimate. Keep the odd part of a polynomial comparison
    in the integrand. Its primitive vanishes at both ends. -/

theorem strictIntegral {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntervalIntegrable f volume 0 b) (hg : IntervalIntegrable g volume 0 b)
    (h : ∀ r ∈ Ioo 0 b, f r < g r) :
    (∫ r in (0 : ℝ)..b, f r) < ∫ r in (0 : ℝ)..b, g r := by
  rw [← sub_pos, ← intervalIntegral.integral_sub hg hf,
    intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp (hg.sub hf)
  apply (integral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · have hs : Ioo 0 b ⊆ Function.support (fun x => g x - f x) :=
      fun x hx => (sub_pos.mpr (h x hx)).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    simpa using hb
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (sub_pos.mpr (h x hx)).le

theorem integrableBetween {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : Measurable f) (hg : IntervalIntegrable g volume 0 b)
    (h : ∀ r ∈ Ioo 0 b, 0 ≤ f r ∧ f r ≤ g r) :
    IntervalIntegrable f volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at hg ⊢
  refine Integrable.mono' hg hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h x hx).1] using (h x hx).2

def P (z A B r : ℝ) := r * (z - r) * (A + B * (z - 2 * r))

theorem intP (z A B : ℝ) : IntervalIntegrable (P z A B) volume 0 z := by
  apply Continuous.intervalIntegrable
  unfold P
  fun_prop

theorem integralP (z A B : ℝ) :
    (∫ r in (0 : ℝ)..z, P z A B r) = z ^ 3 * A / 6 := by
  let F := fun r : ℝ => A * (z * r ^ 2 / 2 - r ^ 3 / 3) + B * (r * (z - r)) ^ 2 / 2
  have hd (r : ℝ) : HasDerivAt F (P z A B r) r := by
    have dr := hasDerivAt_id' r
    unfold F P
    convert (((((dr.pow 2).const_mul z).div_const 2).sub
      ((dr.pow 3).div_const 3)).const_mul A).add
      ((((dr.mul (dr.const_sub z)).pow 2).const_mul B).div_const 2) using 1
    simp only [Pi.mul_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (intP z A B)]
  unfold F
  ring

def kernel (x r : ℝ) := (r * (x - r) / x) * (2 - r * (x - r) / (2 + x - 2 * r))

theorem kernelBound {x z A B C : ℝ} (hz : 0 < z)
    (h : ∀ r ∈ Ioo 0 z, 0 ≤ kernel x r ∧
      P z A B r ≤ kernel x r ∧ kernel x r < P z C 0 r) :
    z ^ 3 * A / 8 ≤ 3 / 4 * (∫ r in (0 : ℝ)..z, kernel x r) ∧
    3 / 4 * (∫ r in (0 : ℝ)..z, kernel x r) < z ^ 3 * C / 8 := by
  have hi := integrableBetween hz (f := kernel x) (by unfold kernel; fun_prop) (intP z C 0)
    fun r hr => ⟨(h r hr).1, (h r hr).2.2.le⟩
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo hz.le (intP z A B) hi
    fun r hr => (h r hr).2.1
  have hu := strictIntegral hz hi (intP z C 0) fun r hr => (h r hr).2.2
  rw [integralP] at hl hu
  constructor <;> linarith

/-- The correction term is bounded by an affine function in the
    centered coordinate. This is the endpoint estimate before reflection. -/
theorem correction {z q r : ℝ} (hz : 0 < z) (hzq : z ≤ q) (hr : r ∈ Ioo 0 z) :
    0 < r * (z - r) / (q + z - 2 * r) ∧
    r * (z - r) / (q + z - 2 * r) ≤ (z ^ 2 / (4 * q ^ 2)) * (q - (z - 2 * r)) := by
  have hq := hz.trans_le hzq
  have hd : 0 < q + z - 2 * r := by linarith [hr.2]
  refine ⟨div_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) hd, ?_⟩
  rw [div_le_iff₀ hd]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hz.le hzq 2))
    (sq_nonneg (z - 2 * r))]

theorem chordCompare {x z q : ℝ} (hx : 0 < x) (hz : 0 < z) (hzq : z ≤ q)
    (he : ∀ r ∈ Ioo 0 z, kernel x r =
      r * (z - r) / x * (q - r * (z - r) / (q + z - 2 * r))) :
    z ^ 3 * ((q - z ^ 2 / (4 * q)) / x) / 8 ≤
      3 / 4 * (∫ r in (0 : ℝ)..z, kernel x r) ∧
    3 / 4 * (∫ r in (0 : ℝ)..z, kernel x r) < z ^ 3 * (q / x) / 8 := by
  have hq := hz.trans_le hzq
  apply kernelBound (B := z ^ 2 / (4 * q ^ 2 * x)) hz
  intro r hr
  rw [he r hr]
  have hp := div_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) hx
  obtain ⟨hl, hu⟩ := correction hz hzq hr
  have hd : 0 < q + z - 2 * r := by linarith [hr.2]
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr ?_), ?_, ?_⟩
  · rw [div_le_iff₀ hd]
    nlinarith [hr.2, mul_nonneg (sub_nonneg.mpr hzq) hq.le,
      mul_nonneg (sub_nonneg.mpr hzq) (sub_pos.mpr hr.2).le]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sub_le_sub_left hu q) hp.le)
    unfold P
    field_simp
    ring
  · refine (mul_lt_mul_of_pos_left (sub_lt_self q hl) hp).trans_eq ?_
    unfold P
    ring

theorem chordSmall {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    u - u ^ 2 / 4 ≤ chord u ∧ chord u < u := by
  let x := 2 * Real.sqrt u
  have hx : 0 < x := by unfold x; positivity
  have hx2 : x ^ 2 = 4 * u := by unfold x; rw [mul_pow, Real.sq_sqrt hu.le]; ring
  have hle : x ≤ 2 := by nlinarith
  have h := chordCompare hx hx hle (by intros; rfl)
  change _ ≤ 3 / 4 * (∫ r in (0 : ℝ)..min 2 x, kernel x r) ∧
    3 / 4 * (∫ r in (0 : ℝ)..min 2 x, kernel x r) < _
  rw [min_eq_right hle]
  convert h using 2
  · rw [show u = x ^ 2 / 4 by linarith]
    field_simp
    ring
  · rw [show u = x ^ 2 / 4 by linarith]
    field_simp
    ring

theorem chordLarge {u : ℝ} (hu : 1 ≤ u) :
    1 - 1 / (4 * u) ≤ chord u ∧ chord u < 1 := by
  let x := 2 * Real.sqrt u
  have hp : 0 < u := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hx2 : x ^ 2 = 4 * u := by unfold x; rw [mul_pow, Real.sq_sqrt hp.le]; ring
  have hle : 2 ≤ x := by nlinarith
  have h := chordCompare hx (by norm_num : (0 : ℝ) < 2) hle (by
    intro r hr
    unfold kernel
    rw [add_comm x 2]
    have hd : 0 < 2 + x - 2 * r := by linarith [hr.2]
    rw [show 2 + x - 2 * r = 2 + x - r * 2 by ring] at hd ⊢
    field_simp
    ring)
  change _ ≤ 3 / 4 * (∫ r in (0 : ℝ)..min 2 x, kernel x r) ∧
    3 / 4 * (∫ r in (0 : ℝ)..min 2 x, kernel x r) < _
  rw [min_eq_left hle]
  convert h using 2
  · rw [← hx2]
    field_simp
    ring
  · field_simp
    ring

theorem chordZero : chord 0 = 0 := by simp [chord]

/-- Measurability with the variable endpoint absorbed into an indicator. -/
theorem measurableChord : Measurable chord := by
  let x := fun u => 2 * Real.sqrt u
  let S := {p : ℝ × ℝ | p.2 ∈ Ioc 0 (min 2 (x p.1))}
  have hx : Measurable x := measurable_const.mul Real.continuous_sqrt.measurable
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.min (hx.comp measurable_fst)))
  let k := fun p : ℝ × ℝ => kernel (x p.1) p.2
  have hk : Measurable k := by unfold k kernel; fun_prop
  have hi := (((hk.indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable)
  convert (measurable_const (a := (3 : ℝ) / 4)).mul hi using 1
  ext u
  have hu : 0 ≤ min 2 (x u) := le_min (by norm_num) (by unfold x; positivity)
  change 3 / 4 * (∫ r in (0 : ℝ)..min 2 (x u), kernel (x u) r) =
    3 / 4 * ∫ r, (Ioc 0 (min 2 (x u))).indicator (kernel (x u)) r
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hu]

/-! A single smooth rational majorant on the whole half-line.
    Here slope is the negative of the derivative of the majorant. -/

def majorant (u : ℝ) := (4 + u) / (4 + 5 * u + 4 * u ^ 2)
def slope (u : ℝ) := (16 + 32 * u + 4 * u ^ 2) / (4 + 5 * u + 4 * u ^ 2) ^ 2

theorem chordBounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ chord u ∧ chord u < 1 ∧ chord u ≤ u ∧ 1 - chord u ≤ majorant u := by
  rcases hu.eq_or_lt with h | h
  · subst u
    norm_num [chordZero, majorant]
  have hd : 0 < 4 + 5 * u + 4 * u ^ 2 := by positivity
  rcases le_total u 1 with hs | hl
  · obtain ⟨hlow, hup⟩ := chordSmall h hs
    refine ⟨by nlinarith, hup.trans_le hs, hup.le, ?_⟩
    apply le_trans (sub_le_sub_left hlow 1)
    unfold majorant
    rw [le_div_iff₀ hd]
    nlinarith only [mul_nonneg (pow_nonneg hu 3) (by linarith : 0 ≤ 11 - 4 * u)]
  · obtain ⟨hlow, hup⟩ := chordLarge hl
    have hz : 1 / (4 * u) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨by linarith, hup, hup.le.trans hl, ?_⟩
    apply le_trans (by linarith : 1 - chord u ≤ 1 / (4 * u))
    unfold majorant
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith

theorem majorantEstimate {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) * majorant u + 2 / 3 * u ^ 2 * slope u ≤ 1 := by
  unfold majorant slope
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg u) (sq_nonneg (8 - 19 * u)),
    pow_nonneg hu 4]

/-- The majorant at y/w, written with a removable singularity filled in. -/
def test (y w : ℝ) := w * (4 * w + y) / (4 * w ^ 2 + 5 * w * y + 4 * y ^ 2)

def testDeriv (y w : ℝ) :=
  y * (16 * w ^ 2 + 32 * w * y + 4 * y ^ 2) / (4 * w ^ 2 + 5 * w * y + 4 * y ^ 2) ^ 2

theorem testEq {y w : ℝ} (hy : 0 < y) (hw : 0 < w) :
    test y w = majorant (y / w) ∧ w * testDeriv y w = (y / w) * slope (y / w) := by
  unfold test testDeriv majorant slope
  have he : 4 + 5 * (y / w) + 4 * (y / w) ^ 2 =
      (4 * w ^ 2 + 5 * w * y + 4 * y ^ 2) / w ^ 2 := by field_simp
  rw [he]
  constructor <;> field_simp

theorem testHasDeriv {y w : ℝ} (hy : 0 < y) (hw : 0 ≤ w) :
    HasDerivAt (test y) (testDeriv y w) w := by
  have dw := hasDerivAt_id' w
  have hd : 4 * w ^ 2 + 5 * w * y + 4 * y ^ 2 ≠ 0 := by positivity
  unfold test testDeriv
  convert (dw.mul ((dw.const_mul 4).add_const y)).div
    (((((dw.pow 2).const_mul 4).add ((dw.const_mul 5).mul_const y))).add_const (4 * y ^ 2)) hd
    using 1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  ring

/-! Integration against the unnormalized beta density. -/

def inverseWeight (a w : ℝ) := betaWeight a w / w

theorem betaPos {a w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : 0 < betaWeight a w := by
  unfold betaWeight
  exact mul_pos (Real.rpow_pos_of_pos hw.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) _)

theorem betaTail {a : ℝ} (ha : 1 < a) :
    IntervalIntegrable (fun w : ℝ => (1 - w) ^ ((a - 3) / 2)) volume 0 1 := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := (a - 3) / 2) (by linarith)
  simpa using (hi.comp_sub_left 1).symm

theorem betaInt {a : ℝ} (ha : 1 < a) :
    IntervalIntegrable (betaWeight a) volume 0 1 :=
  (betaTail ha).continuousOn_mul (Real.continuous_rpow_const (by norm_num)).continuousOn

theorem inverseInt {a : ℝ} (ha : 1 < a) :
    IntervalIntegrable (inverseWeight a) volume 0 1 := by
  refine IntervalIntegrable.congr (f := fun w : ℝ =>
    w ^ ((3 : ℝ) / 2 - 1) * (1 - w) ^ ((a - 3) / 2)) ?_
    ((betaTail ha).continuousOn_mul (Real.continuous_rpow_const (by norm_num)).continuousOn)
  intro w hw
  rw [uIoc_of_le zero_le_one] at hw
  unfold inverseWeight betaWeight
  dsimp only
  rw [Real.rpow_sub_one hw.1.ne']
  ring

theorem betaMassPos {a : ℝ} (ha : 1 < a) : 0 < ∫ w in (0 : ℝ)..1, betaWeight a w := by
  simpa using strictIntegral zero_lt_one (intervalIntegrable_const (c := (0 : ℝ))) (betaInt ha)
    (fun _ hw => betaPos hw)

/-- The factor vanishing at both endpoints in the integration by parts. -/
def flux (a w : ℝ) := w ^ ((3 : ℝ) / 2) * (1 - w) ^ ((a - 1) / 2)

def fluxDeriv (a w : ℝ) :=
  3 / 2 * inverseWeight a w - (a + 2) / 2 * betaWeight a w

theorem fluxZero (a : ℝ) : flux a 0 = 0 := by
  simp [flux, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]

theorem fluxOne {a : ℝ} (ha : 1 < a) : flux a 1 = 0 := by
  simp [flux, Real.zero_rpow (by linarith : (a - 1) / 2 ≠ 0)]

theorem fluxCont {a : ℝ} (ha : 1 < a) : Continuous (flux a) := by
  have ht : Continuous (fun w : ℝ => 1 - w) := continuous_const.sub continuous_id
  exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ (a - 1) / 2)).comp ht)

theorem tailEq {a w : ℝ} (hw : w < 1) :
    (1 - w) ^ ((a - 1) / 2) = (1 - w) ^ ((a - 3) / 2) * (1 - w) := by
  rw [show (a - 1) / 2 = (a - 3) / 2 + 1 by ring,
    Real.rpow_add (sub_pos.mpr hw), Real.rpow_one]

theorem fluxEq {a w : ℝ} (hw : w < 1) :
    flux a w = betaWeight a w * (1 - w) := by
  unfold flux betaWeight
  rw [tailEq hw, mul_assoc]

theorem fluxHasDeriv {a w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (flux a) (fluxDeriv a w) w := by
  have h1 := Real.hasDerivAt_rpow_const (x := w) (p := (3 : ℝ) / 2) (Or.inl hw.1.ne')
  have h2 := ((hasDerivAt_id' w).const_sub 1).rpow_const (p := (a - 1) / 2)
    (Or.inl (sub_pos.mpr hw.2).ne')
  unfold flux fluxDeriv inverseWeight betaWeight
  convert h1.mul h2 using 1
  rw [Real.rpow_sub_one hw.1.ne', tailEq hw.2,
    show (a - 1) / 2 - 1 = (a - 3) / 2 by ring]
  field_simp [hw.1.ne']
  ring

theorem fluxInt {a : ℝ} (ha : 1 < a) :
    IntervalIntegrable (fluxDeriv a) volume 0 1 :=
  ((inverseInt ha).const_mul _).sub ((betaInt ha).const_mul _)

theorem inverseMoment {a : ℝ} (ha : 1 < a) :
    (∫ w in (0 : ℝ)..1, inverseWeight a w) =
      (a + 2) / 3 * ∫ w in (0 : ℝ)..1, betaWeight a w := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fluxCont ha).continuousOn (fun _ hw => fluxHasDeriv hw) (fluxInt ha)
  rw [fluxZero, fluxOne ha] at h
  unfold fluxDeriv at h
  rw [intervalIntegral.integral_sub ((inverseInt ha).const_mul _)
    ((betaInt ha).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  linarith

def productDeriv (a y w : ℝ) :=
  fluxDeriv a w * test y w + flux a w * testDeriv y w

theorem testCont {y : ℝ} (hy : 0 < y) :
    ContinuousOn (test y) (Icc 0 1) :=
  fun _ hw => (testHasDeriv hy hw.1).continuousAt.continuousWithinAt

theorem testDerivCont {y : ℝ} (hy : 0 < y) :
    ContinuousOn (testDeriv y) (Icc 0 1) := by
  unfold testDeriv
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro w hw
  have : 0 ≤ w := hw.1
  positivity

theorem productInt {a y : ℝ} (ha : 1 < a) (hy : 0 < y) :
    IntervalIntegrable (productDeriv a y) volume 0 1 := by
  apply IntervalIntegrable.add
  · apply (fluxInt ha).mul_continuousOn
    rw [uIcc_of_le zero_le_one]
    exact testCont hy
  · apply ((fluxCont ha).intervalIntegrable _ _).mul_continuousOn
    rw [uIcc_of_le zero_le_one]
    exact testDerivCont hy

theorem integrationByParts {a y : ℝ} (ha : 1 < a) (hy : 0 < y) :
    (∫ w in (0 : ℝ)..1, productDeriv a y w) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((fluxCont ha).continuousOn.mul (testCont hy))
    (fun w hw => (fluxHasDeriv hw).mul (testHasDeriv hy hw.1.le)) (productInt ha hy)
  simpa only [productDeriv, Pi.mul_apply, fluxZero, fluxOne ha, zero_mul, sub_zero] using h

/-- Pointwise estimate for the weighted average, with an exact derivative
    that will integrate to zero. -/
def density (a y w : ℝ) := chord (y / w) * betaWeight a w

theorem productIdentity {a y w : ℝ} (hy : 0 < y) (hw : w ∈ Ioo (0 : ℝ) 1) :
    (1 + (a + 2) / 3 * y) * (majorant (y / w) * betaWeight a w) +
        2 / 3 * y * productDeriv a y w =
    ((1 + y / w) * majorant (y / w) +
      2 / 3 * (1 - w) * (y / w) ^ 2 * slope (y / w)) * betaWeight a w := by
  obtain ⟨h1, h2⟩ := testEq hy hw.1
  have ht : testDeriv y w = (y / w) * slope (y / w) / w :=
    (eq_div_iff hw.1.ne').mpr (by rw [mul_comm, h2])
  unfold productDeriv fluxDeriv inverseWeight
  rw [fluxEq hw.2, h1, ht]
  ring

theorem pointwise {a y w : ℝ} (ha : 1 < a) (hy : 0 < y) (hw : w ∈ Ioo (0 : ℝ) 1) :
    (1 + (a + 2) / 3 * y) * (betaWeight a w - density a y w) +
      2 / 3 * y * productDeriv a y w ≤ betaWeight a w := by
  have hb := (betaPos (a := a) hw).le
  have hu := (div_pos hy hw.1).le
  have hc : 0 ≤ 1 + (a + 2) / 3 * y := by
    have : 0 < a := by linarith
    positivity
  have hch := (chordBounds hu).2.2.2
  have h : betaWeight a w - density a y w ≤ majorant (y / w) * betaWeight a w := by
    simpa only [density, sub_mul, one_mul] using mul_le_mul_of_nonneg_right hch hb
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h hc) _).trans ?_
  rw [productIdentity hy hw]
  have hs : 0 ≤ slope (y / w) := by unfold slope; positivity
  have he := majorantEstimate hu
  have hw0 := hw.1.le
  have haux : 0 ≤ w * (y / w) ^ 2 * slope (y / w) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hb) (one_mul _).le
  linarith only [he, haux]

theorem densityInt {a y : ℝ} (ha : 1 < a) (hy : 0 ≤ y) :
    IntervalIntegrable (density a y) volume 0 1 := by
  refine integrableBetween zero_lt_one ?_ (betaInt ha) ?_
  · unfold density betaWeight
    apply Measurable.mul (measurableChord.comp (measurable_const.div measurable_id))
    fun_prop
  · intro w hw
    obtain ⟨hl, hu, _⟩ := chordBounds (div_nonneg hy hw.1.le)
    have hb := (betaPos (a := a) hw).le
    exact ⟨mul_nonneg hl hb, mul_le_of_le_one_left hb hu.le⟩

theorem densityLt {a y : ℝ} (ha : 1 < a) (hy : 0 ≤ y) :
    (∫ w in (0 : ℝ)..1, density a y w) < ∫ w in (0 : ℝ)..1, betaWeight a w := by
  apply strictIntegral zero_lt_one (densityInt ha hy) (betaInt ha)
  intro w hw
  exact mul_lt_of_lt_one_left (betaPos hw) (chordBounds (div_nonneg hy hw.1.le)).2.1

theorem densityUpper {a y : ℝ} (ha : 1 < a) (hy : 0 ≤ y) :
    (∫ w in (0 : ℝ)..1, density a y w) ≤
      (a + 2) / 3 * y * ∫ w in (0 : ℝ)..1, betaWeight a w := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (densityInt ha hy) ((inverseInt ha).const_mul y) (by
      intro w hw
      unfold density inverseWeight
      refine (mul_le_mul_of_nonneg_right (chordBounds (div_nonneg hy hw.1.le)).2.2.1
        (betaPos hw).le).trans_eq ?_
      ring)
  rw [intervalIntegral.integral_const_mul, inverseMoment ha] at h
  exact h.trans_eq (by ring)

theorem averageBound {a y : ℝ} (ha : 1 < a) (hy : 0 < y) :
    (1 + (a + 2) / 3 * y) *
      ((∫ w in (0 : ℝ)..1, betaWeight a w) - (∫ w in (0 : ℝ)..1, density a y w)) ≤
      ∫ w in (0 : ℝ)..1, betaWeight a w := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((((betaInt ha).sub (densityInt ha hy.le)).const_mul (1 + (a + 2) / 3 * y)).add
    ((productInt ha hy).const_mul (2 / 3 * y))) (betaInt ha) (fun _ hw => pointwise ha hy hw)
  rw [intervalIntegral.integral_add
      (((betaInt ha).sub (densityInt ha hy.le)).const_mul _)
      ((productInt ha hy).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integrationByParts ha hy, mul_zero, add_zero,
    intervalIntegral.integral_sub (betaInt ha) (densityInt ha hy.le)] at h
  exact h

theorem multiplierBounds {a : ℝ} (ha : 1 ≤ a) (δ : ℝ) :
    0 < multiplier a δ ∧ 1 - (a + 2) / 12 * δ ^ 2 ≤ multiplier a δ ∧
      (1 + (a + 2) / 12 * δ ^ 2) * multiplier a δ ≤ 1 := by
  by_cases hd : δ = 0
  · subst δ
    simp [multiplier, chordZero]
  let y := δ ^ 2 / 4
  have hy : 0 < y := by unfold y; positivity
  rw [show (a + 2) / 12 * δ ^ 2 = (a + 2) / 3 * y by unfold y; ring]
  rcases ha.eq_or_lt with he | ha
  · subst a
    have hm : multiplier 1 δ = 1 - chord y := by simp [multiplier, y]
    rw [hm, show ((1 : ℝ) + 2) / 3 * y = y by ring]
    obtain ⟨_, hu, hl, hc⟩ := chordBounds hy.le
    refine ⟨sub_pos.mpr hu, sub_le_sub_left hl 1, ?_⟩
    have hs : 0 ≤ slope y := by unfold slope; positivity
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1 + y)).trans ?_
    exact le_trans (le_add_of_nonneg_right (by positivity)) (majorantEstimate hy.le)
  · have hm : multiplier a δ = 1 - (∫ w in (0 : ℝ)..1, density a y w) /
        (∫ w in (0 : ℝ)..1, betaWeight a w) := by
      simp only [multiplier, ite_eq_right ha.ne', density, y, div_div]
    have hp := betaMassPos ha
    rw [hm]
    refine ⟨sub_pos.mpr ((div_lt_one hp).mpr (densityLt ha hy.le)),
      sub_le_sub_left ((div_le_iff₀ hp).mpr (densityUpper ha hy.le)) 1, ?_⟩
    rw [one_sub_div hp.ne', ← mul_div_assoc, div_le_one hp]
    exact averageBound ha hy

theorem invBound {t x : ℝ} (ht : 0 < t) :
    x ≤ t⁻¹ - 1 ↔ (1 + x) * t ≤ 1 := by
  rw [le_sub_iff_add_le, add_comm, ← one_div, le_div_iff₀ ht]

/-- An explicit displacement refutes any coefficient strictly above b.
    Only the linear lower bound for the multiplier is needed here. -/
theorem optimal {m : ℝ → ℝ} {b c : ℝ} (hb : 0 < b)
    (hm : ∀ δ, 0 < m δ ∧ 1 - b * δ ^ 2 ≤ m δ)
    (hc : ∀ δ : ℝ, 0 ≤ δ → c * δ ^ 2 ≤ (m δ)⁻¹ - 1) : c ≤ b := by
  by_contra! h
  have hc0 := hb.trans h
  let δ := Real.sqrt ((c - b) / (2 * c * b))
  have hd : 0 < δ := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h) (by positivity))
  have he : 2 * c * b * δ ^ 2 = c - b := by
    unfold δ
    rw [Real.sq_sqrt (by exact (div_pos (sub_pos.mpr h) (by positivity)).le)]
    field_simp
  have hx := (invBound (hm δ).1).mp (hc δ hd.le)
  have hy := (mul_le_mul_of_nonneg_left (hm δ).2
    (by positivity : 0 ≤ 1 + c * δ ^ 2)).trans hx
  have hz := mul_pos (sub_pos.mpr h) (sq_pos_of_pos hd)
  linarith only [hy, hz, congrArg (fun x : ℝ => x * δ ^ 2) he]

end MultiplierProof

open MultiplierProof in
/-- Lemma 3.1, the sharp scalar multiplier estimate for all real parameters. -/
theorem sharpMultiplier_proof : SharpMultiplier := by
  intro a ha
  constructor
  · intro δ _
    obtain ⟨hp, _, hb⟩ := multiplierBounds ha δ
    exact (invBound hp).mpr hb
  · intro c hc
    exact optimal (m := multiplier a) (by linarith) (fun δ =>
      ⟨(multiplierBounds ha δ).1, (multiplierBounds ha δ).2.1⟩) hc

end Drum
end
