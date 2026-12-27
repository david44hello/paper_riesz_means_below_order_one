-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionSquare

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/- The following beta integral is adapted from Dave Goel, Pólya's bound for
sums of Dirichlet eigenvalues, PolyaSums/Proofs/ElemCalculus.lean, Apache-2.0.
As in Drum.Proofs.Layer, with positive real parameters. -/
theorem betaScaled {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1)) =
      a ^ (s + t - 1) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
  have h := Complex.betaIntegral_scaled (s : ℂ) (t : ℂ) ha
  rw [Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ) (by simpa using hs) (by simpa using ht)] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have e : (∫ x in (0 : ℝ)..a, ((x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - x) ^ ((t : ℂ) - 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le ha.le] at hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2),
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [e, h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cpow ha.le, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]


/-! ## Product law for independent beta variables by triangular integration -/

abbrev unitμ : Measure ℝ := volume.restrict (Ioo 0 1)

def B (p q : ℝ) := Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)
def weight (p q x : ℝ) := x ^ (p - 1) * (1 - x) ^ (q - 1)

theorem intervalEq {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, f t) = ∫ t in Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]

theorem weightIntegral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ t, weight p q t ∂unitμ) = B p q := by
  simpa only [intervalEq zero_le_one, Real.one_rpow, one_mul, B, weight, unitμ] using
    betaScaled zero_lt_one hp hq

theorem weightPos {p q x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < weight p q x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)

theorem Bpos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < B p q :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos hp) (Real.Gamma_pos_of_pos hq))
    (Real.Gamma_pos_of_pos (add_pos hp hq))

theorem triWeightInt {p q x : ℝ} (hp : 1 ≤ p) (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ => t ^ (p - 1) * (x - t) ^ (q - 1)) volume 0 x := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := x) (b := 0)
    (r := q - 1) (by linarith)
  have h' := h.comp_sub_left x
  rw [sub_self, sub_zero] at h'
  exact h'.continuousOn_mul (Real.continuous_rpow_const (sub_nonneg.mpr hp)).continuousOn

theorem weightInt {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) :
    Integrable (weight p q) unitμ :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (triWeightInt hp hq)

/-- A convenient Fubini criterion for nonnegative kernels. -/
theorem jointInt {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℝ}
    (hm : Measurable f) (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ f (x,y))
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (ho : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ) : Integrable f (μ.prod ν) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hi, ho.congr ?_⟩
  filter_upwards [hn] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact (Real.norm_of_nonneg hy).symm

def tri (p q s : ℝ) (f : ℝ → ℝ) (x t : ℝ) :=
  if t < x then (1 - x) ^ (s - 1) * (t ^ (p - 1) * (x - t) ^ (q - 1)) * f t else 0

variable {p q s : ℝ} {f : ℝ → ℝ}

theorem triRow {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ t, tri p q s f x t ∂unitμ) =
      weight (p + q) s x * ∫ w, weight p q w * f (x * w) ∂unitμ := by
  have he : Ioo 0 1 ∩ Iio x = Ioo 0 x := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
  let F := fun t : ℝ => (1 - x) ^ (s - 1) * (t ^ (p - 1) * (x - t) ^ (q - 1)) * f t
  change (∫ t in Ioo 0 1, (Iio x).indicator F t) = _
  rw [setIntegral_indicator measurableSet_Iio, he, ← intervalEq hx.1.le]
  have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) F hx.1.ne'
  rw [mul_zero, mul_one, smul_eq_mul, ← div_eq_inv_mul, eq_div_iff hx.1.ne'] at hs
  rw [← hs, ← intervalIntegral.integral_mul_const, intervalEq zero_le_one, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  dsimp only [F, weight]
  rw [show x - x * w = x * (1 - w) by ring, Real.mul_rpow hx.1.le hw.1.le,
    Real.mul_rpow hx.1.le (sub_nonneg.mpr hw.2.le),
    show p + q - 1 = (p - 1) + (q - 1) + 1 by ring,
    Real.rpow_add hx.1, Real.rpow_add hx.1, Real.rpow_one]
  ring

theorem triCol {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hq : 0 < q) (hs : 0 < s) :
    (∫ x, tri p q s f x t ∂unitμ) = B q s * (weight p (q + s) t * f t) := by
  have he : Ioo 0 1 ∩ Ioi t = Ioo t 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
  let F := fun x : ℝ => (1 - x) ^ (s - 1) * (t ^ (p - 1) * (x - t) ^ (q - 1)) * f t
  change (∫ x in Ioo 0 1, (Ioi t).indicator F x) = _
  rw [setIntegral_indicator measurableSet_Ioi, he, ← intervalEq ht.2.le]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 1 - t) F t
  rw [add_zero, add_sub_cancel] at h
  rw [← h]
  calc
    _ = t ^ (p - 1) * f t * ∫ y in (0 : ℝ)..1-t,
        y ^ (q - 1) * (1 - t - y) ^ (s - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [F]
      rw [add_sub_cancel_left, ← sub_sub]
      ring
    _ = _ := by rw [betaScaled (sub_pos.mpr ht.2) hq hs]; unfold B weight; ring

theorem triInt (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1) :
    Integrable (fun z : ℝ × ℝ => tri p q s f z.1 z.2) (unitμ.prod unitμ) := by
  have hn (x t : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
      0 ≤ tri p q s f x t := by
    unfold tri
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr h).le _)))
        (hf t ht).1
    · exact le_rfl
  have hmeas : Measurable (fun z : ℝ × ℝ => tri p q s f z.1 z.2) := by
    unfold tri
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
  apply jointInt hmeas
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hn x t hx ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    let F := fun t : ℝ => (1 - x) ^ (s - 1) * (t ^ (p - 1) * (x - t) ^ (q - 1)) * f t
    change IntegrableOn ((Iio x).indicator F) (Ioo 0 1)
    have he : Ioo 0 1 ∩ Iio x = Ioo 0 x := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, inter_comm, he,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
    apply MultiplierProof.integrableBetween hx.1 (by unfold F; fun_prop)
      ((triWeightInt hp hq).const_mul ((1 - x) ^ (s - 1)))
    intro t ht
    have hz := hf t ⟨ht.1, ht.2.trans hx.2⟩
    have h0 := mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le (s - 1))
      (mul_nonneg (Real.rpow_nonneg ht.1.le (p - 1))
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le (q - 1)))
    exact ⟨mul_nonneg h0 hz.1, mul_le_of_le_one_right h0 hz.2⟩
  · refine ((weightInt (p := p + q) (by linarith) hs).mul_const (B p q)).mono'
      hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h0 : 0 ≤ (∫ t, tri p q s f x t ∂unitμ) := integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hn x t hx ht)
    rw [Real.norm_of_nonneg h0, triRow hx]
    apply mul_le_mul_of_nonneg_left _ (weightPos hx).le
    rw [← weightIntegral (by linarith : 0 < p) hq]
    apply integral_mono_of_nonneg _ (weightInt hp hq)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have h := hf (x * w) ⟨mul_pos hx.1 hw.1,
        lt_of_le_of_lt (mul_le_of_le_one_right hx.1.le hw.2.le) hx.2⟩
      exact mul_le_of_le_one_right (weightPos hw).le h.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have h := hf (x * w) ⟨mul_pos hx.1 hw.1,
        lt_of_le_of_lt (mul_le_of_le_one_right hx.1.le hw.2.le) hx.2⟩
      exact mul_nonneg (weightPos hw).le h.1

/-- If X has parameters (p+q,s) and w has parameters (p,q), then
    Xw has parameters (p,q+s). Here the densities are unnormalized. -/
theorem betaProduct (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1) :
    (∫ x, weight (p + q) s x * (∫ w, weight p q w * f (x * w) ∂unitμ) ∂unitμ) =
      B q s * ∫ t, weight p (q + s) t * f t ∂unitμ := by
  have h := triInt hp hq hs hm hf
  rw [← integral_const_mul]
  refine Eq.trans ?_ ((integral_integral_swap (f := tri p q s f) h).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (triRow hx).symm
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact triCol ht hq hs

def chordAt (δ x : ℝ) := chord (δ ^ 2 / (4 * x))

theorem chordAtMeas (δ : ℝ) : Measurable (chordAt δ) :=
  MultiplierProof.measurableChord.comp
    (measurable_const.div (measurable_const.mul measurable_id))

theorem chordAtBound (δ : ℝ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ chordAt δ x ∧ chordAt δ x ≤ 1 := by
  have h := MultiplierProof.chordBounds (div_nonneg (sq_nonneg δ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hx.1.le))
  exact ⟨h.1, h.2.1.le⟩

theorem shiftChord {x : ℝ} (hx : 0 < x) (δ w : ℝ) :
    chord ((δ / Real.sqrt x) ^ 2 / (4 * w)) = chordAt δ (x * w) := by
  unfold chordAt
  rw [div_pow, Real.sq_sqrt hx.le, div_div]
  ring_nf

theorem multiplierShift {a x : ℝ} (ha : 1 < a) (hx : 0 < x) (δ : ℝ) :
    multiplier a (δ / Real.sqrt x) =
    1 - (∫ w, weight (5/2) ((a-1)/2) w * chordAt δ (x*w) ∂unitμ) /
      B (5/2) ((a-1)/2) := by
  have he : weight (5/2) ((a-1)/2) = betaWeight a := by
    ext
    unfold weight betaWeight
    rw [show (5:ℝ)/2-1 = 3/2 by norm_num, show (a-1)/2-1 = (a-3)/2 by ring]
  rw [← weightIntegral (by norm_num : (0:ℝ) < 5/2) (by linarith : 0 < (a-1)/2)]
  simp only [multiplier, ite_eq_right ha.ne', shiftChord hx, he, intervalEq zero_le_one, unitμ,
    mul_comm (chordAt _ _)]

theorem multiplierEq {a : ℝ} (ha : 1 < a) (δ : ℝ) :
    multiplier a δ = 1 - (∫ w, weight (5/2) ((a-1)/2) w * chordAt δ w ∂unitμ) /
      B (5/2) ((a-1)/2) := by
  simpa using multiplierShift ha zero_lt_one δ

theorem Bmul {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    B p q * B (p + q) s = B q s * B p (q + s) := by
  have h1 := Real.Gamma_pos_of_pos (add_pos hp hq)
  have h2 := Real.Gamma_pos_of_pos (add_pos hq hs)
  unfold B
  rw [add_assoc]
  field_simp

/-- Unnormalized cutoff average of the actual multiplier. -/
theorem multiplierAverage {a : ℝ} (ha : 1 ≤ a) (hs : 0 < s) (δ : ℝ) :
    (∫ x, weight (a/2 + 2) s x * multiplier a (δ / Real.sqrt x) ∂unitμ) =
      B (a/2 + 2) s * multiplier (a + 2*s) δ := by
  let p : ℝ := 5/2
  let q := (a-1)/2
  have hp : 1 ≤ p := by norm_num [p]
  have hp' : 0 < p := by linarith
  have ht : 1 < a + 2*s := by linarith
  have hts : (a + 2*s - 1)/2 = q+s := by unfold q; ring
  rw [multiplierEq ht, hts]
  rcases ha.eq_or_lt with he | ha
  · subst a
    have h0 : q = 0 := by norm_num [q]
    rw [h0, zero_add, show (1:ℝ)/2+2 = 5/2 by norm_num]
    have hhi := weightInt (p := (5:ℝ)/2) (by norm_num) hs
    have hc : Integrable (fun x => weight (5/2) s x * chordAt δ x) unitμ := by
      refine hhi.mono' (Measurable.aestronglyMeasurable (by
        exact (by unfold weight; fun_prop : Measurable (weight (5/2) s)).mul (chordAtMeas δ))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨hl, hu⟩ := chordAtBound δ x hx
      rw [Real.norm_of_nonneg (mul_nonneg (weightPos hx).le hl)]
      exact mul_le_of_le_one_right (weightPos hx).le hu
    have hb := Bpos (by norm_num : (0:ℝ) < 5/2) hs
    have hex : (∫ x, weight (5/2) s x * multiplier 1 (δ / Real.sqrt x) ∂unitμ) =
        ∫ x, weight (5/2) s x - weight (5/2) s x * chordAt δ x ∂unitμ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [multiplier, chordAt, div_pow, Real.sq_sqrt hx.1.le, div_div, sub_mul, mul_comm]
    rw [hex, integral_sub hhi hc, weightIntegral (by norm_num) hs]
    field_simp
  · have hq : 0 < q := by unfold q; linarith
    have he : a/2+2 = p + q := by unfold p q; ring
    rw [he]
    let row := fun x => weight (p + q) s x *
      (∫ w, weight p q w * chordAt δ (x * w) ∂unitμ)
    have hi : Integrable row unitμ := by
      refine (triInt hp hq hs (chordAtMeas δ) (chordAtBound δ)).integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact triRow hx
    have hex : (∫ x, weight (p + q) s x * multiplier a (δ / Real.sqrt x) ∂unitμ) =
        ∫ x, weight (p + q) s x - row x / B p q ∂unitμ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [multiplierShift ha hx.1, mul_sub, mul_one, ← mul_div_assoc]
    have hr : (∫ x, row x ∂unitμ) =
        B q s * ∫ t, weight p (q + s) t * chordAt δ t ∂unitμ :=
      betaProduct hp hq hs (chordAtMeas δ) (chordAtBound δ)
    rw [hex, integral_sub (weightInt (by linarith) hs) (hi.div_const _),
      weightIntegral (by linarith) hs, integral_div, hr]
    have h1 := Bpos hp' hq
    have h2 := Bpos hp' (add_pos hq hs)
    change _ = B (p + q) s * (1 -
      (∫ t, weight p (q + s) t * chordAt δ t ∂unitμ) / B p (q+s))
    rw [mul_sub, mul_one]
    congr 1
    field_simp
    linear_combination - (∫ t, weight p (q + s) t * chordAt δ t ∂unitμ) * Bmul hp' hq hs

end Projection

end Drum
end
