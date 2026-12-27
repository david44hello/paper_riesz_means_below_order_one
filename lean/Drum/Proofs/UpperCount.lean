-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical

set_option autoImplicit false

/-! Sections 4 and 5. The six analytic inputs below are separate hypotheses.
The Fourier transform in Mathlib uses cycles, so the angular frequency
in the symbols is 2π times the Fourier variable. -/

def ceI {X : Type} [NormedAddCommGroup X] [MeasureSpace X]
    (z : X) (S : Set X) : ℝ :=
  ∫ p in S, (√(1 - ‖p + z‖ ^ 2) - √(1 - ‖p‖ ^ 2)) ^ 2 /
    √|1 - ‖p‖ ^ 2|

def ceMinus {X : Type} [NormedAddCommGroup X] [MeasureSpace X] (z : X) : ℝ :=
  ceI z {p | ‖p‖ < 1}

def cePlus {X : Type} [NormedAddCommGroup X] [MeasureSpace X] (z : X) : ℝ :=
  ceI z {p | 1 < ‖p‖}

def ceW {X : Type} [NormedAddCommGroup X] [MeasureSpace X] (z : X) : ℝ :=
  3 * ceMinus z + 9 * π / 8 * cePlus z

def ceWeight (d : ℕ) (x : ℝ) : ℝ :=
  let z : Euc (d - 1) :=
    if h : 0 < d - 1 then EuclideanSpace.single ⟨0, h⟩ x else 0
  ceW z / (∫ p : Euc (d - 1), √(1 - ‖p‖ ^ 2))

def ceG (x : ℝ) : ℝ := x * √x / (1 + x * √x)

def cePoly (x : ℝ) : ℝ := 4 * √2 / 3 * (x * √x) * (1 - 2 * x / 5)

def ceK (d : ℕ) (x : ℝ) : ℝ :=
  let b := ((d : ℝ) + 2) / 12 * x ^ 2
  b / (1 + b)

def ceExtra (d : ℕ) : ℝ := 32 * √(2 * (d : ℝ) / (d + 2))

variable {d : ℕ}

def ceP (U : Set (Euc d)) : Euc d → ℂ :=
  𝓕 (U.indicator (fun _ => (1 : ℂ)))

def ceR (e ξ : Euc d) : ℝ :=
  2 * π * √(‖ξ‖ ^ 2 - ⟪ξ, e⟫ ^ 2)

def ceB (U : Set (Euc d)) (e : Euc d) (t : ℝ) : ℝ :=
  ∫ ξ, ceK d (t * ceR e ξ) * ‖ceP U ξ‖ ^ 2

def ceCost (U : Set (Euc d)) (v : Euc d → ℂ) (ξ : Euc d) : ℝ :=
  ‖ceP U ξ - v ξ‖ ^ 2 +
    ((multiplier d (2 * π * ‖ξ‖))⁻¹ - 1) * ‖v ξ‖ ^ 2

/-- Section 4, equation geo:weighted. This includes
the joint restriction, trace cancellation, exhaustion and closed-count limit.
The cited phase comparison alone does not assert this estimate. -/
def CountPhaseInput : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ U : Set (Euc d), IsOpen U → volume U < ⊤ →
    ∀ e : Euc d, ‖e‖ = 1 → ∀ E : ℝ, 0 < E →
    Integrable (fun ξ => ‖ceP U ξ‖ ^ 2) ∧
    Integrable (fun ξ => ceWeight d (ceR e ξ / √E) * ‖ceP U ξ‖ ^ 2) ∧
    -countGap U E ≤ weylConst 0 d * E ^ ((d : ℝ) / 2) *
      (∫ ξ, ceWeight d (ceR e ξ / √E) * ‖ceP U ξ‖ ^ 2)

/-- Our one-dimensional calculus inputs. The small-displacement estimate
uses the expansion of I₋, the cap integral and the tangent bound for √(2-x).
The outer estimate includes monotonicity beyond displacement two. -/
def CountLineInput : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    ceMinus x ≤ π / 2 ∧
    (x ≤ 1 → ceMinus x ≤
      (8 * √2 / 3 - (√2 / 2 + π / 2) * x) * (x * √x)) ∧
    cePlus x ≤ cePoly (min x 2)

/-- Our chord disintegration and beta moment. The random variable is
y = √(2/d)/h under the probability measure proportional to h².
This normalization also covers the single chord when d = 2. -/
def CountChordInput : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∀ᵐ y ∂ν, 0 ≤ y) ∧ Integrable (fun y => y ^ 2) ν ∧
    (∫ y, y ^ 2 ∂ν) = 1 ∧
    ∀ x : ℝ, 0 ≤ x →
      Integrable (fun y => ceW (√((d : ℝ) / 2) * x * y)) ν ∧
      ceWeight d x * (π / 2) =
        ∫ y, ceW (√((d : ℝ) / 2) * x * y) ∂ν

/-- Our Stieltjes representation and beta integral, equation un:mix,
pushed forward by r ↦ 1/√r. -/
def CountMixtureInput : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ w ∂ρ, 0 ≤ w) ∧
    Integrable (fun w => w) ρ ∧ (∫ w, w ∂ρ) = 8 / (3 * √3) ∧
    ∀ t : ℝ, 0 ≤ t →
      ceG t = ∫ w, (w * t) ^ 2 / (1 + (w * t) ^ 2) ∂ρ

/-- Our transverse Gaussian and exponential averaging identity, using
Plancherel. The first-moment bound is deliberately coarse and uniform in e.
Only this identity and the support and moment properties of μ are needed. -/
def CountGaussianInput : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ e : Euc d, ‖e‖ = 1 →
    ∃ μ : Measure (Euc d), IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, ⟪z, e⟫ = 0) ∧ Integrable (fun z => ‖z‖) μ ∧
      (∫ z, ‖z‖ ∂μ) ≤ (d : ℝ) + 2 ∧
      ∀ U : Set (Euc d), IsOpen U → volume U < ⊤ → ∀ t : ℝ, 0 ≤ t →
        Integrable (fun ξ => ceK d (t * ceR e ξ) * ‖ceP U ξ‖ ^ 2) ∧
        Integrable (fun z => shiftGap U (t • z)) μ ∧
        2 * ceB U e t = ∫ z, shiftGap U (t • z) ∂μ

/-- Our Fourier trial estimate fo:avg before scalar minimization.
The sharp multiplier inequality is supplied separately by Lemma 3.1. -/
def CountAverageInput : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ U : Set (Euc d), IsFiniteVolOpen U →
    ∃ v : Euc d → ℂ, Integrable (ceCost U v) ∧
      (∫ ξ, ceCost U v ξ) ≤ freq U 1 1

private lemma ce_poly_max (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2) :
    cePoly z ≤ 7 / 5 := by
  have hp : 0 ≤ 4 / 25 * z ^ 2 * (2 - z) + 8 / 25 * z + 6 / 25 := by
    have : 0 ≤ 2 - z := by linarith
    positivity
  have hm : z ^ 3 * (1 - 2 * z / 5) ^ 2 ≤ 27 / 50 := by
    nlinarith only [mul_nonneg (sq_nonneg (z - 3 / 2)) hp]
  have he : cePoly z ^ 2 = 32 / 9 * (z ^ 3 * (1 - 2 * z / 5) ^ 2) := by
    simp only [cePoly, mul_pow, div_pow, Real.sq_sqrt hz,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  nlinarith only [he, hm, sq_nonneg (cePoly z - 7 / 5)]

private lemma ce_line_bound (H : CountLineInput) (x : ℝ) (hx : 0 ≤ x) :
    ceW x ≤ 6 * π * ceG x := by
  obtain ⟨hm, hs, hp⟩ := H x hx
  let u := x * √x
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ (x + x ^ 2) / 2 := by
    have h := mul_nonneg hx (sq_nonneg (√x - 1))
    rw [sub_sq, Real.sq_sqrt hx] at h
    unfold u
    nlinarith only [h]
  have h2 : 1.414 ≤ √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h2' : √2 ≤ 1.4143 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change ceW x ≤ 6 * π * (u / (1 + u))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  by_cases hx1 : x ≤ 1
  · rw [min_eq_left (by linarith : x ≤ 2)] at hp
    have ha : 8 * √2 + 3 * π * √2 / 2 ≤ 18 := by
      nlinarith only [h2', mul_le_mul Real.pi_lt_d2.le h2'
        (Real.sqrt_nonneg _) (by norm_num)]
    have hb : 47 / 5 ≤ 3 * √2 / 2 + 3 * π / 2 + 3 * π * √2 / 5 := by
      nlinarith only [h2, Real.pi_gt_d2, mul_le_mul Real.pi_gt_d2.le h2
        (by norm_num) Real.pi_pos.le]
    have hlin : ceW x ≤ (18 - 47 / 5 * x) * u := by
      have h := mul_le_mul_of_nonneg_right
        (sub_le_sub ha (mul_le_mul_of_nonneg_right hb hx)) hu
      unfold ceW
      unfold cePoly at hp
      dsimp only [u] at h ⊢
      linear_combination 3 * hs hx1 + (9 * π / 8) * hp + h
    have hc : (18 - 47 / 5 * x) * (1 + u) ≤ 6 * π := by
      have h := mul_le_mul_of_nonneg_left hu'
        (show 0 ≤ 18 - 47 / 5 * x by linarith)
      have hq := mul_nonneg (sq_nonneg (x - 3 / 5))
        (show 0 ≤ 47 / 10 * x + 67 / 50 by positivity)
      nlinarith only [h, hq, hx, Real.pi_gt_d2]
    refine (mul_le_mul_of_nonneg_right hlin (by positivity : 0 ≤ 1 + u)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc hu
  have hx1' : 1 ≤ x := le_of_not_ge hx1
  have hxu : x ≤ u := le_mul_of_one_le_right hx
    (by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x])
  have bound (c : ℝ) (h : cePlus x ≤ c) :
      ceW x ≤ (3 / 2 + 9 / 8 * c) * π := by
    unfold ceW
    linear_combination 3 * hm + (9 * π / 8) * h
  by_cases hx2 : x ≤ 11 / 10
  · rw [min_eq_left (by linarith : x ≤ 2)] at hp
    have hu2 : x * √x ≤ 1.16 := by
      change u ≤ _
      nlinarith only [hu', hx2, pow_le_pow_left₀ hx hx2 2]
    have hq : cePoly x ≤ 4 / 3 := by
      have hn : 0 ≤ 1 - 2 * x / 5 := by linarith
      have he : 1 - 2 * x / 5 ≤ 3 / 5 := by linarith
      calc
        cePoly x ≤ (4 : ℝ) * 1.4143 / 3 * 1.16 * (3 / 5) := by unfold cePoly; gcongr
        _ ≤ _ := by norm_num
    refine (mul_le_mul_of_nonneg_right (bound _ (hp.trans hq))
      (by positivity : 0 ≤ 1 + u)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right (hx1'.trans hxu) Real.pi_pos.le]
  · have hq := ce_poly_max (min x 2) (le_min hx (by norm_num)) (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right (bound _ (hp.trans hq))
      (by positivity : 0 ≤ 1 + u)).trans ?_
    have h11 : 11 / 10 ≤ u := (le_of_not_ge hx2).trans hxu
    nlinarith only [Real.pi_pos, mul_le_mul_of_nonneg_right h11 Real.pi_pos.le]

private lemma ce_tangent (t y : ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    ceG (t * y) ≤ ceG t +
      (t * √t / (1 + t * √t) ^ 2 * (3 / 4)) * (y ^ 2 - 1) := by
  let a := t * √t
  let b := y * √y
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hpow : b - 1 ≤ 3 / 4 * (y ^ 2 - 1) := by
    have h (v : ℝ) (hv : 0 ≤ v) :
        v ^ 2 * v - 1 ≤ 3 / 4 * ((v ^ 2) ^ 2 - 1) := by
      nlinarith only [mul_nonneg (sq_nonneg (v - 1))
        (show 0 ≤ 3 * v ^ 2 + 2 * v + 1 by positivity)]
    simpa only [b, Real.sq_sqrt hy] using h (√y) (Real.sqrt_nonneg _)
  unfold ceG
  rw [Real.sqrt_mul ht, show t * y * (√t * √y) = a * b by unfold a b; ring]
  change a * b / (1 + a * b) ≤ a / (1 + a) + (a / (1 + a) ^ 2 * _) * _
  calc
    _ ≤ a / (1 + a) + a / (1 + a) ^ 2 * (b - 1) := by
      field_simp
      nlinarith only [sq_nonneg (a * b - a)]
    _ ≤ _ := by
      rw [mul_assoc (a / (1 + a) ^ 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma ce_chord_bound (L : CountLineInput) (C : CountChordInput)
    (hd : 2 ≤ d) (x : ℝ) (hx : 0 ≤ x) :
    ceWeight d x ≤ 12 * ceG (√((d : ℝ) / 2) * x) := by
  obtain ⟨ν, hν, hpos, hi, hm, hc⟩ := C d hd
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨hw, he⟩ := hc x hx
  let t := √((d : ℝ) / 2) * x
  let c := t * √t / (1 + t * √t) ^ 2 * (3 / 4)
  have ht : 0 ≤ t := by unfold t; positivity
  have hi' : Integrable (fun y => c * (y ^ 2 - 1)) ν :=
    (hi.sub (integrable_const (μ := ν) (1 : ℝ))).const_mul c
  have hg : Integrable (fun y => ceG t + c * (y ^ 2 - 1)) ν :=
    (integrable_const _).add hi'
  have hav : (∫ y, ceG t + c * (y ^ 2 - 1) ∂ν) = ceG t := by
    rw [integral_add (integrable_const (ceG t)) hi', integral_const_mul,
      integral_sub hi (integrable_const (1 : ℝ)), hm]
    simp
  have h : (∫ y, ceW (t * y) ∂ν) ≤
      ∫ y, 6 * π * (ceG t + c * (y ^ 2 - 1)) ∂ν := by
    refine integral_mono_ae hw (hg.const_mul _) ?_
    filter_upwards [hpos] with y hy
    exact (ce_line_bound L _ (mul_nonneg ht hy)).trans
      (mul_le_mul_of_nonneg_left (ce_tangent t y ht hy) (by positivity))
  rw [integral_const_mul, hav] at h
  change ceWeight d x * (π / 2) = ∫ y, ceW (t * y) ∂ν at he
  rw [← he] at h
  change ceWeight d x ≤ 12 * ceG t
  apply le_of_mul_le_mul_right _ (show 0 < π / 2 by positivity)
  linear_combination h

private def ceDiff (U : Set (Euc d)) (q : Euc d) :=
  (U \ translateSet U q) ∪ (translateSet U q \ U)

private lemma ce_translate_volume (S : Set (Euc d)) (q : Euc d) :
    volume (translateSet S q) = volume S := by
  have h : translateSet S q = (fun x => x + -q) ⁻¹' S := by
    ext x
    simp [translateSet, sub_eq_add_neg]
  rw [h, measure_preimage_add_right]

private lemma ce_diff_volume (U : Set (Euc d)) (q : Euc d) :
    volume (ceDiff U q) ≤ volume U + volume U := by
  calc
    _ ≤ volume (U ∪ translateSet U q) :=
      measure_mono (Set.union_subset_union Set.diff_subset Set.diff_subset)
    _ ≤ volume U + volume (translateSet U q) := measure_union_le _ _
    _ = _ := by rw [ce_translate_volume]

private lemma ce_shift_add {U : Set (Euc d)} (hf : volume U < ⊤) (p q : Euc d) :
    shiftGap U (p + q) ≤ shiftGap U p + shiftGap U q := by
  have hfin (v : Euc d) : volume (ceDiff U v) ≠ ⊤ :=
    ((ce_diff_volume U v).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hf⟩)).ne
  have hs : ceDiff U (p + q) ⊆ ceDiff U p ∪ translateSet (ceDiff U q) p := by
    intro x
    simp only [ceDiff, translateSet, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
    rw [show x - (p + q) = x - p - q by abel]
    tauto
  have h := (measure_mono (μ := volume) hs).trans (measure_union_le _ _)
  rw [ce_translate_volume] at h
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin p, hfin q⟩) h
  rw [ENNReal.toReal_add (hfin p) (hfin q)] at h'
  exact h'

private lemma ce_shift_nat {U : Set (Euc d)} (hf : volume U < ⊤)
    (n : ℕ) (q : Euc d) : shiftGap U ((n : ℝ) • q) ≤ n * shiftGap U q := by
  induction n with
  | zero => simp [shiftGap, translateSet, vol]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
    exact (ce_shift_add hf _ _).trans (add_le_add ih le_rfl)

private lemma ce_pieces (x : ℝ) (hx : 0 ≤ x) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ x ≤ n ∧ (n : ℝ) ≤ 1 + x := by
  refine ⟨⌊x⌋₊ + 1, ?_⟩
  push_cast
  exact ⟨by positivity, (Nat.lt_floor_add_one x).le, by linarith [Nat.floor_le hx]⟩

private lemma ce_small_B (S : SharpMultiplier) (A : CountAverageInput)
    (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (e : Euc d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hi : Integrable (fun ξ => ceK d (t * ceR e ξ) * ‖ceP U ξ‖ ^ 2)) :
    ceB U e t ≤ freq U 1 1 := by
  obtain ⟨v, hv, ha⟩ := A d hd U hU
  refine (integral_mono hi hv ?_).trans ha
  intro ξ
  let c := ((d : ℝ) + 2) / 12 * (t * ceR e ξ) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 0 ≤ ceR e ξ := by unfold ceR; positivity
  have hh : t * ceR e ξ ≤ 2 * π * ‖ξ‖ := by
    refine (mul_le_of_le_one_left hr ht').trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, sub_le_self _ (sq_nonneg _)⟩) (by positivity)
  have hs := (S d (by exact_mod_cast (show 1 ≤ d by omega))).1
    (2 * π * ‖ξ‖) (by positivity)
  have hb : c ≤ (multiplier d (2 * π * ‖ξ‖))⁻¹ - 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht hr) hh 2)
      (show 0 ≤ ((d : ℝ) + 2) / 12 by positivity)).trans hs
  have hn : (‖ceP U ξ‖ - ‖v ξ‖) ^ 2 ≤ ‖ceP U ξ - v ξ‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_norm_sub_norm_le (ceP U ξ) (v ξ)) 2
  change c / (1 + c) * ‖ceP U ξ‖ ^ 2 ≤ ceCost U v ξ
  calc
    _ ≤ (‖ceP U ξ‖ - ‖v ξ‖) ^ 2 + c * ‖v ξ‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [sq_nonneg ((1 + c) * ‖v ξ‖ - ‖ceP U ξ‖)]
    _ ≤ _ := add_le_add hn (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

private lemma ce_mixed_bound (P : CountPhaseInput) (L : CountLineInput)
    (C : CountChordInput) (M : CountMixtureInput) (hd : 2 ≤ d)
    {U : Set (Euc d)} (ho : IsOpen U) (hf : volume U < ⊤)
    (e : Euc d) (he : ‖e‖ = 1) (E : ℝ) (hE : 0 < E)
    (k F : ℝ) (hB : ∀ t : ℝ, 0 ≤ t → ceB U e t ≤ (1 + t * k) * F) :
    -countGap U E ≤ weylConst 0 d * E ^ ((d : ℝ) / 2) *
      ((12 + ceExtra d * (k / √E)) * F) := by
  obtain ⟨hp, hw, hphase⟩ := P d hd U ho hf e he E hE
  obtain ⟨ρ, hρ, hpos, hi, hm, hmix⟩ := M
  letI : IsProbabilityMeasure ρ := hρ
  let a := √(6 * (d : ℝ) / (d + 2)) / √E
  have ha : 0 ≤ a := by unfold a; positivity
  let f := fun (ξ : Euc d) (w : ℝ) => ceK d (a * w * ceR e ξ) * ‖ceP U ξ‖ ^ 2
  have hj : Integrable (Function.uncurry f) (volume.prod ρ) := by
    have hp' := hp.mul_prod (integrable_const (μ := ρ) (1 : ℝ))
    simp only [mul_one] at hp'
    have hc : Continuous (fun p : Euc d × ℝ => ceK d (a * p.2 * ceR e p.1)) := by
      unfold ceK ceR
      dsimp only
      exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
    refine hp'.mono' (hc.aestronglyMeasurable.mul hp'.aestronglyMeasurable) ?_
    filter_upwards with p
    let b := ((d : ℝ) + 2) / 12 * (a * p.2 * ceR e p.1) ^ 2
    have hb : 0 ≤ b := by unfold b; positivity
    change ‖b / (1 + b) * ‖ceP U p.1‖ ^ 2‖ ≤ ‖ceP U p.1‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
  have hleft : Integrable (fun ξ => ∫ w, f ξ w ∂ρ) := by
    first | exact hj.integral_prod_left | exact hj.integral_prod_right
  have hright : Integrable (fun w => ∫ ξ, f ξ w) ρ := by
    first | exact hj.integral_prod_right | exact hj.integral_prod_left
  have hk (r : ℝ) (hr : 0 ≤ r) :
      ceG (√((d : ℝ) / 2) * (r / √E)) = ∫ w, ceK d (a * w * r) ∂ρ := by
    rw [hmix _ (by positivity)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have heq : ((d : ℝ) + 2) / 12 * (a * w * r) ^ 2 =
        (w * (√((d : ℝ) / 2) * (r / √E))) ^ 2 := by
      unfold a
      simp only [mul_pow, div_pow, Real.sq_sqrt hE.le,
        Real.sq_sqrt (show 0 ≤ (d : ℝ) / 2 by positivity),
        Real.sq_sqrt (show 0 ≤ 6 * (d : ℝ) / (d + 2) by positivity)]
      field_simp
      <;> ring
    simp only [ceK, heq]
  have hcomp : (∫ ξ, ceWeight d (ceR e ξ / √E) * ‖ceP U ξ‖ ^ 2) ≤
      ∫ ξ, 12 * (∫ w, f ξ w ∂ρ) := by
    refine integral_mono hw (hleft.const_mul _) fun ξ => ?_
    have hr : 0 ≤ ceR e ξ := by unfold ceR; positivity
    have h := ce_chord_bound L C hd (ceR e ξ / √E) (by positivity)
    rw [hk _ hr] at h
    dsimp only [f]
    rw [integral_mul_const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  rw [integral_const_mul, integral_integral_swap hj] at hcomp
  have hscale : (∫ w, ∫ ξ, f ξ w ∂volume ∂ρ) ≤
      ∫ w, (1 + a * k * w) * F ∂ρ := by
    refine integral_mono_ae hright
      (((integrable_const (μ := ρ) (1 : ℝ)).add (hi.const_mul (a * k))).mul_const F) ?_
    filter_upwards [hpos] with w hw'
    change ceB U e (a * w) ≤ (1 + a * k * w) * F
    rw [mul_right_comm a k w]
    exact hB _ (mul_nonneg ha hw')
  rw [integral_mul_const, integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul, hm, show (∫ _ : ℝ, (1 : ℝ) ∂ρ) = 1 by simp] at hscale
  have hextra : ceExtra d =
      12 * √(6 * (d : ℝ) / (d + 2)) * (8 / (3 * √3)) := by
    unfold ceExtra
    rw [show 6 * (d : ℝ) / (d + 2) = 3 * (2 * (d : ℝ) / (d + 2)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have : 0 < √3 := by positivity
    field_simp
    <;> ring
  refine hphase.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (weylConst_pos (by norm_num) d).le (by positivity)))
  refine (hcomp.trans (mul_le_mul_of_nonneg_left hscale (by norm_num))).trans ?_
  rw [hextra]
  unfold a
  exact le_of_eq (by ring)

/-- Lemma 4.1 via the same mixture as Lemma 5.1. Subdivision is applied
pointwise to each transverse Gaussian displacement before averaging. -/
theorem translationBound_proof (P : CountPhaseInput) (L : CountLineInput)
    (C : CountChordInput) (M : CountMixtureInput) (G : CountGaussianInput) :
    TranslationBound := by
  intro d hd
  have hw := weylConst_pos (by norm_num : (0 : ℝ) ≤ 0) d
  have hx : 0 ≤ ceExtra d := by unfold ceExtra; positivity
  refine ⟨weylConst 0 d * (12 + ceExtra d * ((d : ℝ) + 2)) / 2, by positivity, ?_⟩
  intro U ho hf e he E hE
  obtain ⟨μ, hμ, hperp, hi, hm, hg⟩ := G d hd e he
  letI : IsProbabilityMeasure μ := hμ
  let D := transverseGap U e E
  have hub (q : Euc d) (hq : ⟪q, e⟫ = 0) (hn : ‖q‖ ≤ (√E)⁻¹) :
      shiftGap U q ≤ D := by
    unfold D transverseGap
    refine le_csSup ?_ ⟨q, ⟨hq, hn⟩, rfl⟩
    refine ⟨(volume U + volume U).toReal, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.ne, hf.ne⟩) (ce_diff_volume U v)
  have hD : 0 ≤ D := (show 0 ≤ shiftGap U 0 from ENNReal.toReal_nonneg).trans
    (hub 0 (by simp) (by rw [norm_zero]; positivity))
  have hB (t : ℝ) (ht : 0 ≤ t) :
      ceB U e t ≤ (1 + t * (((d : ℝ) + 2) * √E)) * (D / 2) := by
    obtain ⟨_, hzi, hz⟩ := hg U ho hf t ht
    have hi' := (integrable_const (μ := μ) (1 : ℝ)).add (hi.const_mul (t * √E))
    have h : (∫ z, shiftGap U (t • z) ∂μ) ≤
        ∫ z, (1 + t * √E * ‖z‖) * D ∂μ := by
      refine integral_mono_ae hzi (hi'.mul_const D) ?_
      filter_upwards [hperp] with z hz'
      obtain ⟨n, hn, hlo, hhi⟩ := ce_pieces (t * √E * ‖z‖) (by positivity)
      have hq : ‖(t / n) • z‖ ≤ (√E)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_div]
        field_simp
        <;> nlinarith only [hlo]
      have hu := hub ((t / n) • z) (by rw [real_inner_smul_left, hz', mul_zero]) hq
      have hs := ce_shift_nat hf n ((t / n) • z)
      rw [smul_smul, show (n : ℝ) * (t / n) = t by field_simp] at hs
      exact hs.trans ((mul_le_mul_of_nonneg_left hu hn.le).trans
        (mul_le_mul_of_nonneg_right hhi hD))
    rw [← hz, integral_mul_const, integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul, show (∫ _ : Euc d, (1 : ℝ) ∂μ) = 1 by simp] at h
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (show 0 ≤ t * √E by positivity)) hD
    nlinarith only [h, h']
  have h := ce_mixed_bound P L C M hd ho hf e he E hE _ _ hB
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hE).ne'] at h
  unfold D at h
  linear_combination h

/-- Lemma 5.1. Integer subdivision of the shift identity gives the
linear growth estimate for B directly from the scalar estimate on [0,1]. -/
theorem countError_proof (S : SharpMultiplier) (P : CountPhaseInput)
    (L : CountLineInput) (C : CountChordInput) (M : CountMixtureInput)
    (G : CountGaussianInput) (A : CountAverageInput) : CountError := by
  intro d hd
  constructor
  · have hb : √(2 * (d : ℝ) / (d + 2)) ≤ 10 / 7 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    unfold countConstant
    linarith
  intro U hU E hE hE1
  let e : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨μ, hμ, _, _, _, hg⟩ := G d hd e he
  letI : IsProbabilityMeasure μ := hμ
  have hz := hg U hU.1 hU.2.2
  have hsmall (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ceB U e t ≤ freq U 1 1 :=
    ce_small_B S A hd hU e t ht ht' (hz t ht).1
  have hF : 0 ≤ freq U 1 1 := by
    refine le_trans ?_ (hsmall 1 zero_le_one le_rfl)
    unfold ceB
    exact integral_nonneg fun ξ => by unfold ceK; positivity
  have hB (t : ℝ) (ht : 0 ≤ t) :
      ceB U e t ≤ (1 + t * 1) * freq U 1 1 := by
    obtain ⟨n, hn, hlo, hhi⟩ := ce_pieces t ht
    have hu : 0 ≤ t / n := by positivity
    have hs := hsmall (t / n) hu ((div_le_one hn).mpr hlo)
    have h : (∫ z, shiftGap U (t • z) ∂μ) ≤
        ∫ z, (n : ℝ) * shiftGap U ((t / n) • z) ∂μ := by
      refine integral_mono (hz t ht).2.1 ((hz _ hu).2.1.const_mul _) fun z => ?_
      have h' := ce_shift_nat hU.2.2 n ((t / n) • z)
      rw [smul_smul, show (n : ℝ) * (t / n) = t by field_simp] at h'
      exact h'
    rw [integral_const_mul, ← (hz t ht).2.2, ← (hz _ hu).2.2] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hs hn.le,
      mul_le_mul_of_nonneg_right hhi hF]
  have h := ce_mixed_bound P L C M hd hU.1 hU.2.2 e he E hE 1 _ hB
  have hpow : E ^ ((d : ℝ) / 2) = E ^ (((d : ℝ) - 1) / 2) * √E := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hE]
    congr 1
    ring
  have hc : √E * (12 + ceExtra d * (1 / √E)) ≤ countConstant d := by
    have hs : √E ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hE1⟩
    have hp := Real.sqrt_pos.mpr hE
    rw [show √E * (12 + ceExtra d * (1 / √E)) = 12 * √E + ceExtra d by
      field_simp
      <;> ring]
    change 12 * √E + ceExtra d ≤ 12 + ceExtra d
    linarith
  rw [hpow] at h
  have hw := weylConst_pos (by norm_num : (0 : ℝ) ≤ 0) d
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hF)
    (show 0 ≤ weylConst 0 d * E ^ (((d : ℝ) - 1) / 2) by positivity)
  linear_combination h + ht

end Drum
end
