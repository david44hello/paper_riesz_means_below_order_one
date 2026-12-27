-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ProfileDefs
public import Drum.Proofs.LocalRanksFlat
public import Drum.Proofs.FixedGap
public import Drum.Proofs.ChordAverageMeasure
public import Drum.Proofs.MovingMoment

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Profile
open Moving
open LocalRanks (unitMoment)

/-! A2. Radial tests on the original domains.

We use the layer parameter t = |z|²/2. The two Gaussian tests then
have affine exponential layer densities. Integer subdivision controls
the integrals over balls directly, including at small radii.

The normalization is computed by slicing the ball in coordinate zero
and applying the Gamma recurrence. This avoids a separate projection
hypothesis. The only geometric assumptions on the sequence are those
in `Radial` itself. -/

section
variable {d : ℕ} {V : Set (Euc d)}

private def radialBallMass (V : Set (Euc d)) (r : ℝ) :=
  ∫ z in Metric.ball (0 : Euc d) r, shiftGap V z

private theorem radialBallNonneg (V : Set (Euc d)) (r : ℝ) :
    0 ≤ radialBallMass V r :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private theorem radialGapIntegrable (hV : IsFiniteVolOpen V) (r : ℝ) :
    IntegrableOn (shiftGap V) (Metric.ball (0 : Euc d) r) := by
  have hc : IntegrableOn (fun _ => 2 * vol V) (Metric.ball (0 : Euc d) r) :=
    integrableOn_const measure_ball_lt_top.ne
  refine hc.mono' (Fixed.measurable_shiftGap hV.1).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ shiftGap V z from ENNReal.toReal_nonneg)]
  exact LocalRanks.gap_le hV z

private theorem radialBallScale (V : Set (Euc d)) {r : ℝ} (hr : 0 < r) :
    radialBallMass V r =
      r ^ d * ∫ z in LocalRanks.unit d, shiftGap V (r • z) := by
  let f := (Metric.ball (0 : Euc d) r).indicator (shiftGap V)
  have h := Measure.integral_comp_smul volume f r
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr _)),
    smul_eq_mul] at h
  have he : (fun z => f (r • z)) =
      (LocalRanks.unit d).indicator (fun z => shiftGap V (r • z)) := by
    funext z
    have hz : r • z ∈ Metric.ball (0 : Euc d) r ↔ z ∈ LocalRanks.unit d := by
      simp only [LocalRanks.unit, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le]
      constructor
      · intro hz
        apply (mul_lt_mul_iff_right₀ hr).mp
        rwa [mul_one]
      · intro hz
        simpa only [mul_one] using mul_lt_mul_of_pos_left hz hr
    simp only [f, Set.indicator, hz]
  have hu : MeasurableSet (LocalRanks.unit d) := measurableSet_ball
  rw [he, integral_indicator hu] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]
  unfold radialBallMass f
  rw [integral_indicator measurableSet_ball]

private theorem radialBallTranslation (hd : 0 < d) (V : Set (Euc d))
    {r : ℝ} (hr : 0 < r) :
    radialBallMass V r = r ^ (d+1) * unitMoment d * translation V r := by
  have hb : 0 < unitMoment d := Fixed.beta_pos hd
  rw [radialBallScale V hr]
  change _ = r ^ (d+1) * unitMoment d *
    ((∫ z in LocalRanks.unit d, shiftGap V (r • z)) / (r * unitMoment d))
  rw [pow_succ]
  field_simp <;> ring

/-- The two halves of a symmetric difference have equal volume.
The one-sided subdivision estimate therefore suffices. -/
private theorem radialIntegerStep (hV : IsFiniteVolOpen V) (n : ℕ) (z : Euc d) :
    shiftGap V ((n : ℝ) • z) ≤ 2 * (n : ℝ) * shiftGap V z := by
  let W := translateSet V (n • z)
  have h₁ : vol (V \ W) + vol (V ∩ W) = vol V :=
    measureReal_sdiff_add_inter
      (Fixed.translate_open hV.1 (n • z)).measurableSet hV.2.2.ne
  have h₂ : vol (W \ V) + vol (W ∩ V) = vol W :=
    measureReal_sdiff_add_inter hV.1.measurableSet
      (Fixed.translate_finite hV (n • z)).2.2.ne
  rw [inter_comm W V, show vol W = vol V from vol_translateSet V (n • z)] at h₂
  have h₃ : vol (V \ W) ≤ n * shiftGap V z :=
    LocalRanks.shift_steps hV n z
  rw [Nat.cast_smul_eq_nsmul, Fixed.shiftGap_eq hV]
  change vol (V \ W) + vol (W \ V) ≤ _
  linarith only [h₁,h₂,h₃]

private def radialEnvelope (d : ℕ) (r : ℝ) :=
  (2 : ℝ) ^ (d+1) * (2 * unitMoment d) * (1 + r ^ (d+1))

/-- Enlarge to the next integer ball, then subdivide each of its shifts.
The resulting polynomial bound is uniform after division by M. -/
private theorem radialBallBound (hV : IsFiniteVolOpen V) (hM : 0 < sizeAtOne V)
    {r : ℝ} (hr : 0 < r) :
    radialBallMass V r ≤ radialEnvelope d r * sizeAtOne V := by
  obtain ⟨n, hlt, hu⟩ : ∃ n : ℕ, r < (n : ℝ) ∧ (n : ℝ) ≤ r + 1 := by
    refine ⟨⌊r⌋₊ + 1, ?_⟩
    push_cast
    exact ⟨Nat.lt_floor_add_one r, add_le_add (Nat.floor_le hr.le) le_rfl⟩
  have hn := hr.trans hlt
  have hp : (n : ℝ) ^ (d+1) ≤ (2 : ℝ) ^ (d+1) * (1 + r ^ (d+1)) := by
    rcases le_total r 1 with h | h
    · refine (pow_le_pow_left₀ hn.le (show (n : ℝ) ≤ 2 by linarith) (d+1)).trans ?_
      exact le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity))
    · have h' := pow_le_pow_left₀ hn.le (show (n : ℝ) ≤ 2*r by linarith) (d+1)
      rw [mul_pow] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hs : Metric.ball (0 : Euc d) r ⊆ Metric.ball 0 (n : ℝ) :=
    Metric.ball_subset_ball hlt.le
  have hb := LocalRanks.moment_nonneg d
  calc
    radialBallMass V r ≤ radialBallMass V n :=
      setIntegral_mono_set (radialGapIntegrable hV n)
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        (Eventually.of_forall fun _ => @hs _)
    _ ≤ (n : ℝ) ^ d *
        ∫ z in LocalRanks.unit d, 2 * (n : ℝ) * shiftGap V z := by
      rw [radialBallScale V hn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        ((LocalRanks.gap_int hM).const_mul (2 * (n : ℝ)))
        (Eventually.of_forall (radialIntegerStep hV n))
    _ = (n : ℝ) ^ (d+1) * (2 * unitMoment d * sizeAtOne V) := by
      rw [integral_const_mul, LocalRanks.gap_avg hM, pow_succ]
      ring
    _ ≤ (2 : ℝ) ^ (d+1) * (1 + r ^ (d+1)) *
        (2 * unitMoment d * sizeAtOne V) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = radialEnvelope d r * sizeAtOne V := by unfold radialEnvelope; ring

private def radialRadius (t : ℝ) := Real.sqrt (2*t)

private def radialDensity (a b t : ℝ) := Real.exp (-t) * (a + b*t)

/-- The Gamma integral in `Moving.kernel_moment`, applied to two
successive powers, evaluates the signed affine exponential density. -/
private theorem radialDensityMoment (a b : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun t => radialDensity a b t * t ^ p) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), radialDensity a b t * t ^ p) =
      Real.Gamma (p+1) * (a + b * (p+1)) := by
  have hm (q : ℝ) (hq : 0 ≤ q) :
      IntegrableOn (fun t => Real.exp (-t) * t ^ q) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ q) = Real.Gamma (q+1) := by
    have H := Moving.kernel_moment (show -1 < q by linarith) zero_lt_one
    rw [Real.one_rpow, div_one, add_comm (1 : ℝ) q] at H
    simpa only [Moving.Paired, Moving.kernel, neg_one_mul] using H
  have h₀ := hm p hp
  have h₁ := hm (p+1) (by positivity)
  have he : EqOn (fun t => radialDensity a b t * t ^ p)
      (fun t => a * (Real.exp (-t) * t ^ p) +
        b * (Real.exp (-t) * t ^ (p+1))) (Ioi 0) := by
    intro t ht
    change 0 < t at ht
    dsimp only [radialDensity]
    rw [Real.rpow_add ht, Real.rpow_one]
    ring
  rw [integrableOn_congr_fun he measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi he]
  refine ⟨(h₀.1.const_mul a).add (h₁.1.const_mul b), ?_⟩
  rw [integral_add (h₀.1.const_mul a) (h₁.1.const_mul b),
    integral_const_mul, integral_const_mul, h₀.2, h₁.2,
    Real.Gamma_add_one (by positivity : p+1 ≠ 0)]
  ring

private theorem radialPowerMoment (a b : ℝ) (n : ℕ) :
    IntegrableOn (fun t => radialDensity a b t * radialRadius t ^ n) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), radialDensity a b t * radialRadius t ^ n) =
      Real.sqrt 2 ^ n *
        (Real.Gamma ((n : ℝ)/2+1) * (a + b * ((n : ℝ)/2+1))) := by
  have h := radialDensityMoment a b (show 0 ≤ (n : ℝ)/2 by positivity)
  have he : EqOn (fun t => radialDensity a b t * radialRadius t ^ n)
      (fun t => Real.sqrt 2 ^ n * (radialDensity a b t * t ^ ((n : ℝ)/2)))
      (Ioi 0) := by
    intro t ht
    change 0 < t at ht
    have hx : t ^ ((n : ℝ)/2) = Real.sqrt t ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      ring
    dsimp only [radialRadius]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow, hx]
    ring
  rw [integrableOn_congr_fun he measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi he]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

private theorem radialDensityTail (a b s : ℝ) :
    (∫ t in Ioi s, radialDensity a b t) =
      Real.exp (-s) * (a + b * (s+1)) := by
  have he : (∫ t in Ioi s, radialDensity a b t) =
      ∫ t in Ioi (0 : ℝ), radialDensity a b (t+s) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ s]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have ht : s < t+s ↔ 0 < t := by constructor <;> intro h <;> linarith
    simp only [Set.indicator, mem_Ioi, ht]
  have h₀ : (∫ t in Ioi (0 : ℝ), radialDensity (a+b*s) b t) = a+b*s+b := by
    simpa only [Real.rpow_zero, mul_one, zero_add, Real.Gamma_one, one_mul] using
      (radialDensityMoment (a+b*s) b (show (0 : ℝ) ≤ 0 from le_rfl)).2
  have hshift (t : ℝ) : radialDensity a b (t+s) =
      Real.exp (-s) * radialDensity (a+b*s) b t := by
    unfold radialDensity
    rw [show -(t+s) = -t + -s by ring, Real.exp_add]
    ring
  rw [he]
  simp_rw [hshift]
  rw [integral_const_mul, h₀]
  ring

private theorem radialMajorant (d : ℕ) (a b : ℝ) :
    IntegrableOn (fun t => ‖radialDensity a b t‖ *
      radialEnvelope d (radialRadius t)) (Ioi 0) := by
  have h₀ : IntegrableOn (radialDensity a b) (Ioi 0) := by
    simpa only [Real.rpow_zero, mul_one] using
      (radialDensityMoment a b (show (0 : ℝ) ≤ 0 from le_rfl)).1
  have h₁ := (radialPowerMoment a b (d+1)).1
  refine ((h₀.norm.add h₁.norm).mul_const
    ((2 : ℝ) ^ (d+1) * (2 * unitMoment d))).congr (Eventually.of_forall ?_)
  intro t
  have hr : 0 ≤ radialRadius t := Real.sqrt_nonneg _
  change (‖radialDensity a b t‖ +
    ‖radialDensity a b t * radialRadius t ^ (d+1)‖) * _ = _
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hr (d+1))]
  unfold radialEnvelope
  ring

/-- Signed layer cake. Absolute integrability on the product is
established before interchanging the two integrals. -/
private theorem radialLayerCake (hV : IsFiniteVolOpen V) (hM : 0 < sizeAtOne V)
    (a b : ℝ) :
    IntegrableOn (fun t => radialDensity a b t *
      radialBallMass V (radialRadius t)) (Ioi 0) ∧
    (∫ z, (∫ t in Ioi (‖z‖^2/2), radialDensity a b t) * shiftGap V z) =
      ∫ t in Ioi (0 : ℝ), radialDensity a b t * radialBallMass V (radialRadius t) := by
  let S (t : ℝ) := Metric.ball (0 : Euc d) (radialRadius t)
  let F (t : ℝ) (z : Euc d) := radialDensity a b t * (S t).indicator (shiftGap V) z
  have hs (t) : MeasurableSet (S t) := measurableSet_ball
  have hF : Measurable (Function.uncurry F) := by
    have hS : MeasurableSet {p : ℝ × Euc d | p.2 ∈ S p.1} := by
      change MeasurableSet {p : ℝ × Euc d | dist p.2 0 < Real.sqrt (2*p.1)}
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    have hw : Measurable (radialDensity a b) := by unfold radialDensity; fun_prop
    exact (hw.comp measurable_fst).mul
      (((Fixed.measurable_shiftGap hV.1).comp measurable_snd).indicator hS)
  have hrow (t) : (∫ z, F t z) =
      radialDensity a b t * radialBallMass V (radialRadius t) := by
    unfold F
    rw [integral_const_mul, integral_indicator (hs t)] <;> rfl
  have hnorm (t) : (∫ z, ‖F t z‖) =
      ‖radialDensity a b t‖ * radialBallMass V (radialRadius t) := by
    have hp (z : Euc d) : 0 ≤ (S t).indicator (shiftGap V) z :=
      Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) z
    simp only [F, norm_mul, fun z => Real.norm_of_nonneg (hp z),
      integral_const_mul, integral_indicator (hs t)] <;> rfl
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun t =>
        ((radialGapIntegrable hV (radialRadius t)).integrable_indicator
          (hs t)).const_mul (radialDensity a b t)
    · change Integrable (fun t => ∫ z, ‖F t z‖) (volume.restrict (Ioi (0 : ℝ)))
      have hm : Measurable (Function.uncurry (fun t z => ‖F t z‖)) := hF.norm
      have hm' : Measurable (fun t => ∫ z, ‖F t z‖) :=
        hm.stronglyMeasurable.integral_prod_right.measurable
      refine ((radialMajorant d a b).mul_const (sizeAtOne V)).mono'
        hm'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hr : 0 < radialRadius t :=
        Real.sqrt_pos.mpr (mul_pos (by norm_num) (show 0 < t from ht))
      have hn : 0 ≤ ∫ z, ‖F t z‖ := integral_nonneg fun _ => norm_nonneg _
      change ‖(∫ z, ‖F t z‖)‖ ≤
        ‖radialDensity a b t‖ * radialEnvelope d (radialRadius t) * sizeAtOne V
      rw [Real.norm_of_nonneg hn, hnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (radialBallBound hV hM hr) (norm_nonneg _)
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall hrow), ?_⟩
  calc
    _ = ∫ z, ∫ t in Ioi (0 : ℝ), F t z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      let s := ‖z‖^2/2
      have hs₀ : 0 ≤ s := by unfold s; positivity
      have sub : Ioi s ⊆ Ioi 0 := fun _ hx => lt_of_le_of_lt hs₀ hx
      have he : (fun t => F t z) =
          (Ioi s).indicator (fun t => radialDensity a b t * shiftGap V z) := by
        funext t
        have hx : z ∈ S t ↔ t ∈ Ioi s := by
          simp only [S, radialRadius, Metric.mem_ball, dist_zero_right,
            Real.lt_sqrt (norm_nonneg z), mem_Ioi, s]
          constructor <;> intro h <;> linarith
        by_cases ht : t ∈ Ioi s
        · simp only [F, Set.indicator_of_mem ht, Set.indicator_of_mem (hx.mpr ht)]
        · simp only [F, Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (mt hx.mp ht), mul_zero]
      dsimp only
      rw [he, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr sub,
        integral_mul_const]
    _ = ∫ t in Ioi (0 : ℝ), ∫ z, F t z := (integral_integral_swap (f := F) hi).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hrow)

private theorem radialAbsInterval {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ioo (-r) r, |t|) = r^2 := by
  have hc : Continuous (fun t : ℝ => |t|) := by fun_prop
  have hl : (∫ t in (-r)..0, |t|) = ∫ t in (-r)..0, -t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (neg_nonpos.mpr hr)] at ht
    exact abs_of_nonpos ht.2
  have hu : (∫ t in (0 : ℝ)..r, |t|) = ∫ t in (0 : ℝ)..r, t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    exact abs_of_nonneg ht.1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -r ≤ r by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-r) 0) (hc.intervalIntegrable 0 r),
    hl, hu, intervalIntegral.integral_neg, integral_id, integral_id]
  ring

/-- The coordinate moment of the ball is the integral of the squared
half-chord over the perpendicular ball. -/
private theorem radialUnitMoment (n : ℕ) :
    unitMoment (n+1) = ChordAverage.mass n := by
  let f := (LocalRanks.unit (n+1)).indicator (fun z => |z 0|)
  have hu : MeasurableSet (LocalRanks.unit (n+1)) := measurableSet_ball
  have hc : Continuous (fun z : Euc (n+1) => |z 0|) :=
    (EuclideanSpace.proj (0 : Fin (n+1)) : Euc (n+1) →L[ℝ] ℝ).continuous.abs
  have hv : IntegrableOn (fun z : Euc (n+1) => |z 0|) (LocalRanks.unit (n+1)) :=
    Fixed.int_ball hc
  have hi : Integrable f := hv.integrable_indicator hu
  have hj : Integrable (fun p : ℝ × Euc n => f (ChordAverage.join p))
      (volume.prod volume) :=
    ((ChordAverage.join_preserving (n := n)).integrable_comp_emb
      ChordAverage.join_embedding).mpr hi
  have he : unitMoment (n+1) = ∫ z, f z := by
    simp only [LocalRanks.unitMoment, f, integral_indicator hu,
      dif_pos (show 0 < n+1 by omega)] <;> rfl
  have hm : ChordAverage.mass n = ∫ z : Euc n, ChordAverage.h z ^ 2 := by
    unfold ChordAverage.mass
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [ChordAverage.hzero hz]
  rw [he, ← ChordAverage.join_preserving.integral_comp ChordAverage.join_embedding f, hm]
  change (∫ p : ℝ × Euc n, f (ChordAverage.join p) ∂volume.prod volume) = _
  rw [integral_prod_symm _ hj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hx (t : ℝ) : ChordAverage.join (t,z) ∈ LocalRanks.unit (n+1) ↔
      t ∈ Ioo (-ChordAverage.h z) (ChordAverage.h z) := by
    rw [LocalRanks.unit, Metric.mem_ball, dist_zero_right, mem_Ioo, ← abs_lt,
      ChordAverage.h, Real.lt_sqrt (abs_nonneg _), sq_abs]
    constructor <;> intro h <;>
      nlinarith [ChordAverage.join_norm t z, norm_nonneg (ChordAverage.join (t,z))]
  have hf : (fun t => f (ChordAverage.join (t,z))) =
      (Ioo (-ChordAverage.h z) (ChordAverage.h z)).indicator (fun t => |t|) := by
    funext t
    simp only [f, Set.indicator, hx, ChordAverage.join_zero]
  change (∫ t : ℝ, f (ChordAverage.join (t,z))) = _
  rw [hf, integral_indicator measurableSet_Ioo]
  exact radialAbsInterval (Real.sqrt_nonneg _)

/-- The ball moment, the radial Gamma moment, and the Gaussian
normalizing factor combine to give the one-dimensional constant. -/
private theorem radialNormalization (hd : 2 ≤ d) :
    unitMoment d * (Real.sqrt 2 ^ (d+1) *
      Real.Gamma (((d+1 : ℕ) : ℝ)/2+1)) /
      Real.sqrt (2*Real.pi) ^ d = 2 * phi 0 := by
  cases d with
  | zero => omega
  | succ n =>
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hg := Real.Gamma_pos_of_pos (show 0 < (n : ℝ)/2+1 by positivity)
    have hb : vol (ChordAverage.base n) =
        Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ)/2+1) := by
      rw [vol, ChordAverage.base, EuclideanSpace.volume_ball, Fintype.card_fin,
        ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    have hc : ((n+1+1 : ℕ) : ℝ)/2 = (n : ℝ)/2+1 := by push_cast; ring
    have h₂ : Real.sqrt 2 ^ (n+1+1) = Real.sqrt 2 ^ n * 2 := by
      calc
        _ = Real.sqrt 2 ^ n * Real.sqrt 2 ^ 2 := pow_add _ n 2
        _ = _ := by rw [Real.sq_sqrt (by norm_num)]
    have hφ : phi 0 = 1 / Real.sqrt (2*Real.pi) := by simp [phi]
    rw [radialUnitMoment, ChordAverage.mass_eq, hb, hc, h₂, hφ,
      Real.Gamma_add_one (by positivity : (n : ℝ)/2+1 ≠ 0),
      pow_succ (Real.sqrt (2*Real.pi)) n,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    field_simp <;> ring

private theorem radialAffineTest (hd : 2 ≤ d) {U : ℕ → Set (Euc d)}
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U)
    (a b : ℝ) (hab : a + b * (((d+1 : ℕ) : ℝ)/2+1) = 1)
    {K : Euc d → ℝ}
    (hK : ∀ z, K z = (∫ t in Ioi (‖z‖^2/2), radialDensity a b t) /
      Real.sqrt (2*Real.pi) ^ d) :
    Limit (scale U) (fun i => ∫ z, K z * shiftGap (U i) z) (2 * phi 0) := by
  let F (i : ℕ) (t : ℝ) := radialDensity a b t *
    radialBallMass (U i) (radialRadius t) / scale U i
  let L (t : ℝ) := radialDensity a b t * (radialRadius t ^ (d+1) * unitMoment d)
  have hlim : Tendsto (fun i => ∫ t in Ioi (0 : ℝ), F i t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), L t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖radialDensity a b t‖ * radialEnvelope d (radialRadius t))
      ?_ ?_ (radialMajorant d a b) ?_
    · filter_upwards [scale_pos hf] with i hi
      exact ((radialLayerCake (hU i) hi a b).1.div_const (scale U i)).aestronglyMeasurable
    · filter_upwards [scale_pos hf] with i hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hr : 0 < radialRadius t :=
        Real.sqrt_pos.mpr (mul_pos (by norm_num) (show 0 < t from ht))
      unfold F
      rw [norm_div, norm_mul, Real.norm_of_nonneg (radialBallNonneg _ _),
        Real.norm_of_nonneg hi.le, div_le_iff₀ hi, mul_assoc]
      exact mul_le_mul_of_nonneg_left (radialBallBound (hU i) hi hr) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hr : 0 < radialRadius t :=
        Real.sqrt_pos.mpr (mul_pos (by norm_num) (show 0 < t from ht))
      have h := (hf (radialRadius t) hr).const_mul (L t)
      rw [mul_one] at h
      refine h.congr' (Eventually.of_forall fun i => ?_)
      dsimp only [F, L, scale]
      rw [radialBallTranslation (by omega : 0 < d) (U i) hr]
      ring
  have hc : (∫ t in Ioi (0 : ℝ), L t) / Real.sqrt (2*Real.pi) ^ d =
      2 * phi 0 := by
    have he : L = fun t => unitMoment d *
        (radialDensity a b t * radialRadius t ^ (d+1)) := by
      funext t
      unfold L
      ring
    rw [he, integral_const_mul, (radialPowerMoment a b (d+1)).2, hab, mul_one]
    exact radialNormalization hd
  have h := hlim.div_const (Real.sqrt (2*Real.pi) ^ d)
  rw [hc] at h
  unfold Limit
  refine h.congr' ?_
  filter_upwards [scale_pos hf] with i hi
  unfold F
  rw [integral_div, ← (radialLayerCake (hU i) hi a b).2]
  have he (z : Euc d) : K z * shiftGap (U i) z =
      ((∫ t in Ioi (‖z‖^2/2), radialDensity a b t) * shiftGap (U i) z) /
        Real.sqrt (2*Real.pi) ^ d := by
    rw [hK z, div_mul_eq_mul_div]
  simp_rw [he]
  rw [integral_div]
  ring

end

/-- A2, the two radial tests. For the Laplacian the layer density
is `(2t-d-2) exp(-t)`. Its extra Gamma moment cancels the dimension
term and leaves exactly the Gaussian first absolute moment. -/
theorem radial_proof {d : ℕ} (hd : 2 ≤ d) : Radial d := by
  intro U hU hf
  constructor
  · refine radialAffineTest hd hU hf 1 0 (by ring) (K := G) ?_
    intro z
    rw [radialDensityTail, G, neg_div]
    ring
  · refine radialAffineTest hd hU hf (-(d : ℝ)-2) 2
      (by push_cast; ring) (K := lapG) ?_
    intro z
    rw [radialDensityTail, lapG, G, neg_div]
    ring

end Profile
end Drum
end
