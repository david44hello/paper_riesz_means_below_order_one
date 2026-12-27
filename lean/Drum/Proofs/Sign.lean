-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Scale
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-!
## Corollary 8.3

Use the probability law with density σ(1-z)^(σ-1) on (0,1).
Multiplication by z^(d/2) and normalization give the beta law in
the paper. Working with the original law permits a finite sum
calculation of the spectral average.
-/

/-- Scalar beta integral and elementary tail integral, cited facts.
The two integral identities concern the same probability measure. -/
def SignedBetaIntegrals : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ a : ℝ, 0 ≤ a →
        (∫ z, (if a ≤ z then (1 : ℝ) else 0) ∂μ) = (max (1 - a) 0) ^ σ) ∧
      ∀ p : ℝ, -1 < p → Integrable (fun z : ℝ => z ^ p) μ ∧
        (∫ z, z ^ p ∂μ) =
          Real.Gamma (1 + p) * Real.Gamma (1 + σ) / Real.Gamma (1 + σ + p)

/-- Our intermediate strict-count estimate from the proof of Theorem 8.1,
after dilation, the pointwise trigonometric bounds and Cauchy--Schwarz,
before choosing the axial coordinate or minimizing over tests.
The transverse energy is the total energy minus the axial energy.
In dimension one this difference vanishes, so the denominator can be
written uniformly as `max 1 (d-1)`. -/
def SignedAxialEstimate : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {v : Euc d → ℝ}, v ∈ testFunctions U → ∀ (i : Fin d) {q : ℝ}, 0 < q →
      vol U - (strictCount U (q ^ 2) : ℝ) / (weylConst 0 d * q ^ d) ≤
        (Real.pi / 2) ^ 2 *
          ((∫ x in U, (1 - v x) ^ 2) + (d : ℝ) * energy v / q ^ 2 +
            3 / 2 * Real.sqrt (∫ x in U, (1 - v x) ^ 2) *
              Real.sqrt ((d : ℝ) ^ 2 * (energy v - mass (pd i v)) /
                max 1 ((d : ℝ) - 1) / q ^ 2))

private lemma signed83_ne (hU : IsFiniteVolOpen U) : U ≠ ∅ := by
  rintro rfl
  simpa using hU.2.1

private lemma signed83_zero (U : Set (Euc d)) (q : ℝ) :
    freq U 0 q = vol U -
      (dirichletCount U (q ^ 2) : ℝ) / (weylConst 0 d * q ^ d) := by
  simp [freq, riesz, Real.rpow_natCast]

private lemma signed83_pow (d : ℕ) {z : ℝ} (hz : 0 < z) :
    Real.sqrt z ^ d = z ^ ((d : ℝ) / 2) := by
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le,
    show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]

private lemma signed83_mem (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (j : ℕ) (E : ℝ) :
    dirichletEig0 U j ≤ E ↔ j < dirichletCount U E := by
  simpa [dirichletEig, Nat.succ_le_iff] using
    (le_dirichletCount_iff_eig_le hd hU (E := E) (n := j + 1) (by omega)).symm

/-- Integrate the closed counting function by summing the scalar tails.
Only the first `N_U(k²)` indices can contribute. -/
private lemma signed83_layer (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hk : 0 < k) (hσ : 0 < σ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ z ∂μ, z ∈ Set.Ioc (0 : ℝ) 1)
    (ht : ∀ a : ℝ, 0 ≤ a →
      (∫ z, (if a ≤ z then (1 : ℝ) else 0) ∂μ) = (max (1 - a) 0) ^ σ) :
    Integrable (fun z : ℝ => (dirichletCount U (k ^ 2 * z) : ℝ)) μ ∧
      (∫ z, (dirichletCount U (k ^ 2 * z) : ℝ) ∂μ) =
        rieszMean σ U (k ^ 2) / k ^ (2 * σ) := by
  let n := dirichletCount U (k ^ 2)
  let F (j : ℕ) (z : ℝ) :=
    if dirichletEig0 U j / k ^ 2 ≤ z then (1 : ℝ) else 0
  have hF (j : ℕ) : Integrable (F j) μ := by
    have he : F j = (Set.Ici (dirichletEig0 U j / k ^ 2)).indicator
        (fun _ : ℝ => (1 : ℝ)) := by
      funext z
      simp [F, Set.indicator]
    rw [he]
    exact (integrable_const _).indicator measurableSet_Ici
  have hae : (fun z : ℝ => (dirichletCount U (k ^ 2 * z) : ℝ)) =ᵐ[μ]
      fun z => ∑ j ∈ Finset.range n, F j z := by
    filter_upwards [hs] with z hz
    let m := dirichletCount U (k ^ 2 * z)
    have hmn : m ≤ n := by
      by_contra! h
      have he := (signed83_mem hd hU n (k ^ 2 * z)).mpr h
      have hle : k ^ 2 * z ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hz.2
      exact (lt_irrefl n) ((signed83_mem hd hU n _).mp (he.trans hle))
    have he (j : ℕ) : F j z = if j < m then (1 : ℝ) else 0 := by
      unfold F
      simp only [div_le_iff₀ (sq_pos_of_pos hk), mul_comm z, signed83_mem hd hU, m]
    have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    change (m : ℝ) = ∑ j ∈ Finset.range n, F j z
    simp_rw [he]
    rw [← Finset.sum_filter, hf]
    simp
  refine ⟨(integrable_finsetSum (Finset.range n) (fun j _ => hF j)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ (fun j _ => hF j)]
  unfold rieszMean
  rw [if_neg (signed83_ne hU), tsum_eq_sum (s := Finset.range n) ?_, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hkσ : k ^ (2 * σ) = (k ^ 2) ^ σ := by
      rw [Real.rpow_mul hk.le, Real.rpow_two]
    have he : 1 - dirichletEig0 U j / k ^ 2 = (k ^ 2 - dirichletEig0 U j) / k ^ 2 := by
      rw [sub_div, div_self (sq_pos_of_pos hk).ne']
    unfold F
    rw [ht _ (div_nonneg (dirichletEig0_nonneg U j) (sq_nonneg _)), he, hkσ,
      ← Real.div_rpow (le_max_right _ _) (sq_nonneg k)]
    rcases le_total 0 (k ^ 2 - dirichletEig0 U j) with h | h
    · rw [max_eq_left (div_nonneg h (sq_nonneg _)), max_eq_left h]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)),
        max_eq_right h, zero_div]
  · intro j hj
    have hj' : ¬ dirichletEig0 U j ≤ k ^ 2 := by
      rw [signed83_mem hd hU]
      exact fun h => hj (Finset.mem_range.mpr h)
    rw [max_eq_right (sub_nonpos.mpr (not_le.mp hj').le), Real.zero_rpow hσ.ne']

/-- Transport an affine bound in `1/z` through the beta average.
The normalization is the ratio of Weyl constants. The neighboring
gamma integrals give the inverse moment `(d+2σ)/d`. -/
private lemma signed83_average (hβ : SignedBetaIntegrals)
    (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k)
    (hσ : 0 ≤ σ) (hs : σ < 1) {c A B : ℝ}
    (h : ∀ z : ℝ, 0 < z → z ≤ 1 →
      c * freq U 0 (k * Real.sqrt z) ≤ A + B / z) :
    c * freq U σ k ≤ A + B * (((d : ℝ) + 2 * σ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  rcases eq_or_lt_of_le hσ with hzero | hpos
  · subst σ
    simpa only [Real.sqrt_one, mul_one, mul_zero, add_zero, div_self hd0.ne', div_one]
      using h 1 zero_lt_one le_rfl
  obtain ⟨μ, hP, hZ, ht, hb⟩ := hβ σ hpos hs
  letI : IsProbabilityMeasure μ := hP
  let p := (d : ℝ) / 2
  let M := weylConst σ d / weylConst 0 d
  let L := weylConst 0 d * k ^ d
  have hp : 0 < p := by unfold p; positivity
  have hsp : 0 < σ + p := by positivity
  have hL0 := weylConst_pos (σ := 0) le_rfl d
  have hLσ := weylConst_pos hσ d
  have hM : 0 < M := div_pos hLσ hL0
  have hL : 0 < L := mul_pos hL0 (pow_pos hk d)
  obtain ⟨ip, hpint⟩ := hb p (by linarith)
  obtain ⟨iq, hqint⟩ := hb (p - 1) (by linarith)
  have hm : (∫ z, z ^ p ∂μ) = M := by
    rw [hpint]
    dsimp only [M, p, weylConst]
    rw [add_zero, Real.Gamma_one]
    field_simp <;> ring
  have hm' : (∫ z, z ^ (p - 1) ∂μ) = M * (((d : ℝ) + 2 * σ) / d) := by
    rw [← hm, hqint, hpint, show 1 + (p - 1) = p by ring,
      show 1 + σ + (p - 1) = σ + p by ring,
      show 1 + σ + p = σ + p + 1 by ring, add_comm 1 p,
      Real.Gamma_add_one hp.ne', Real.Gamma_add_one hsp.ne']
    dsimp only [p]
    field_simp <;> ring
  obtain ⟨ic, hc⟩ := signed83_layer hd hU hk hpos hZ ht
  refine le_of_mul_le_mul_right ?_ hM
  calc
    c * freq U σ k * M =
        ∫ z, c * (vol U * z ^ p -
          (dirichletCount U (k ^ 2 * z) : ℝ) * L⁻¹) ∂μ := by
      rw [integral_const_mul, integral_sub (ip.const_mul _) (ic.mul_const _),
        integral_const_mul, integral_mul_const, hm, hc]
      simp only [freq, riesz, if_neg hpos.ne', Real.rpow_add hk, Real.rpow_natCast]
      dsimp only [M, L]
      field_simp <;> ring
    _ ≤ ∫ z, (A * z ^ p + B * z ^ (p - 1)) ∂μ := by
      refine integral_mono_ae (((ip.const_mul _).sub (ic.mul_const _)).const_mul _)
        ((ip.const_mul _).add (iq.const_mul _)) ?_
      filter_upwards [hZ] with z hz
      have hz0 : 0 < z := hz.1
      have hzp : 0 < z ^ p := Real.rpow_pos_of_pos hz0 p
      have hh := mul_le_mul_of_nonneg_right (h z hz0 hz.2) hzp.le
      rw [signed83_zero, mul_pow, Real.sq_sqrt hz0.le, mul_pow,
        signed83_pow d hz0, ← mul_assoc (weylConst 0 d) (k ^ d)] at hh
      change c * (vol U - (dirichletCount U (k ^ 2 * z) : ℝ) / (L * z ^ p)) *
        z ^ p ≤ (A + B / z) * z ^ p at hh
      change c * (vol U * z ^ p - (dirichletCount U (k ^ 2 * z) : ℝ) * L⁻¹) ≤
        A * z ^ p + B * z ^ (p - 1)
      rw [Real.rpow_sub hz0, Real.rpow_one]
      calc
        _ = c * (vol U - (dirichletCount U (k ^ 2 * z) : ℝ) / (L * z ^ p)) *
              z ^ p := by field_simp <;> ring
        _ ≤ _ := hh.trans_eq (by ring)
    _ = (A + B * (((d : ℝ) + 2 * σ) / d)) * M := by
      rw [integral_add (ip.const_mul _) (iq.const_mul _), integral_const_mul,
        integral_const_mul, hm, hm']
      ring

private lemma signed83_quadratic (X Y : ℝ) :
    (Real.pi / 2) ^ 2 * (X ^ 2 + 12 * Y ^ 2 + 3 * Real.sqrt 3 * X * Y) ≤
      32 * (X ^ 2 + Y ^ 2) := by
  have hr : Real.sqrt 3 ^ 2 * X ^ 2 = 3 * X ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hq : X ^ 2 + 12 * Y ^ 2 + 3 * Real.sqrt 3 * X * Y ≤
      51 / 4 * (X ^ 2 + Y ^ 2) := by
    nlinarith only [hr, sq_nonneg X, sq_nonneg (Y - 2 * Real.sqrt 3 * X)]
  have hπ : (Real.pi / 2) ^ 2 * (51 / 4) ≤ 32 := by
    linarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
  refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hπ (by positivity)

/-- Choose a coordinate whose axial energy is at least the mean.
Apply the quadratic estimate at each frequency with the same test,
so that the resulting bound is affine in the inverse squared frequency. -/
private lemma signed83_test (hAx : SignedAxialEstimate) (hd : 1 ≤ d)
    (hU : IsFiniteVolOpen U) {v : Euc d → ℝ} (hv : v ∈ testFunctions U)
    {q : ℝ} (hq : 0 < q) :
    freq U 0 q ≤ 32 * ((∫ x in U, (1 - v x) ^ 2) +
      (d : ℝ) * energy v / q ^ 2 / 12) := by
  have hi (i : Fin d) : Integrable (fun x => (pd i v x) ^ 2) := by
    have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (pd i v) :=
      (hv.1.fderiv_right (by simp)).clm_apply contDiff_const
    have hs : HasCompactSupport (pd i v) :=
      hv.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
    exact (show Continuous (fun x => pd i v x ^ 2) from hc.continuous.pow 2).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  have hsum : energy v = ∑ i : Fin d, mass (pd i v) := by
    unfold energy gradSq mass
    rw [integral_finsetSum _ (fun i _ => hi i)]
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun j => mass (pd j v)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have ha : energy v ≤ (d : ℝ) * mass (pd i v) := by
    calc
      energy v = ∑ j : Fin d, mass (pd j v) := hsum
      _ ≤ ∑ _j : Fin d, mass (pd i v) := Finset.sum_le_sum fun j hj => hmax j hj
      _ = _ := by simp
  let T := (d : ℝ) ^ 2 * (energy v - mass (pd i v)) / max 1 ((d : ℝ) - 1)
  have hE := energy_nonneg v
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hT : T ≤ (d : ℝ) * energy v := by
    unfold T
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hd0 hE))
    nlinarith only [mul_le_mul_of_nonneg_left ha hd0]
  let A := ∫ x in U, (1 - v x) ^ 2
  let X := Real.sqrt A
  let Y := Real.sqrt ((d : ℝ) * energy v / q ^ 2 / 12)
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hX : X ^ 2 = A := Real.sq_sqrt hA
  have hY : Y ^ 2 = (d : ℝ) * energy v / q ^ 2 / 12 := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt (T / q ^ 2) ≤ 2 * Real.sqrt 3 * Y := by
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hT (sq_nonneg q))).trans_eq ?_
    have he : (2 * Real.sqrt 3 * Y) ^ 2 = (d : ℝ) * energy v / q ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hY]
      ring
    rw [← he, Real.sqrt_sq (by positivity)]
  have hfin : {j : ℕ | dirichletEig0 U j ≤ q ^ 2}.Finite :=
    (Set.finite_lt_nat (dirichletCount U (q ^ 2))).subset
      fun j hj => (signed83_mem hd hU j _).mp hj
  have hcnt : strictCount U (q ^ 2) ≤ dirichletCount U (q ^ 2) := by
    unfold strictCount dirichletCount
    split_ifs
    · exact le_rfl
    · exact Set.ncard_le_ncard (fun j hj => (show dirichletEig0 U j < q ^ 2 from hj).le) hfin
  have hL := weylConst_pos (σ := 0) le_rfl d
  rw [signed83_zero]
  refine (sub_le_sub_left (div_le_div_of_nonneg_right
    (show (strictCount U (q ^ 2) : ℝ) ≤ (dirichletCount U (q ^ 2) : ℝ) by exact_mod_cast hcnt)
    (show 0 ≤ weylConst 0 d * q ^ d by positivity)) (vol U)).trans ?_
  refine (hAx hd hU hv i hq).trans (le_trans ?_ ((signed83_quadratic X Y).trans_eq ?_))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change A + (d : ℝ) * energy v / q ^ 2 + 3 / 2 * X * Real.sqrt (T / q ^ 2) ≤
      X ^ 2 + 12 * Y ^ 2 + 3 * Real.sqrt 3 * X * Y
    rw [hX, hY]
    have hcross := mul_le_mul_of_nonneg_left hr (show 0 ≤ (3 : ℝ) / 2 * X by positivity)
    linear_combination hcross
  · rw [hX, hY]

private lemma signed83_dilation (hU : IsFiniteVolOpen U) (hk : 0 < k) :
    IsFiniteVolOpen (dilateSet k U) ∧ freq (dilateSet k U) 1 1 = k ^ d * freq U 1 k := by
  exact ⟨dilate_open hU hk, dilate_freq hU hk zero_lt_one⟩

private lemma signed83_half {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    1 / Real.sqrt z ≤ t / 2 + 1 / (2 * t) / z := by
  calc
    _ = Real.sqrt z / z := by
      rw [div_eq_div_iff (Real.sqrt_pos.mpr hz).ne' hz.ne', one_mul,
        ← sq, Real.sq_sqrt hz.le]
    _ ≤ _ := by
      have he : (t * Real.sqrt z) ^ 2 = t ^ 2 * z := by
        rw [mul_pow, Real.sq_sqrt hz.le]
      field_simp
      nlinarith only [he, sq_nonneg (t * Real.sqrt z - 1)]

private lemma signed83_lower_point (hCount : CountError) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) (hk : 0 < k) (hF : 0 ≤ freq U 1 k)
    {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz1 : z ≤ 1) :
    -1 * freq U 0 (k * Real.sqrt z) ≤
      countConstant d * freq U 1 k * (t / 2) + countConstant d * freq U 1 k / (2 * t) / z := by
  obtain ⟨hV, hscale⟩ := signed83_dilation hU hk
  have hc := (hCount hd).2 hV hz hz1
  unfold countGap at hc
  rw [vol_dilateSet hk, dirichletCount_dilateSet hk, hscale] at hc
  have hC : 0 ≤ countConstant d := by unfold countConstant; positivity
  have hL := weylConst_pos (σ := 0) le_rfl d
  have hp := mul_le_mul_of_nonneg_right (signed83_half ht hz)
    (Real.rpow_nonneg hz.le ((d : ℝ) / 2))
  have he : 1 / Real.sqrt z * z ^ ((d : ℝ) / 2) = z ^ (((d : ℝ) - 1) / 2) := by
    rw [show ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 - 1 / 2 by ring,
      Real.rpow_sub hz, ← Real.sqrt_eq_rpow]
    ring
  rw [he] at hp
  have hw := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ countConstant d * weylConst 0 d * k ^ d * freq U 1 k by positivity)
  rw [signed83_zero, mul_pow, Real.sq_sqrt hz.le, mul_pow, signed83_pow d hz,
    neg_one_mul, neg_sub, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linear_combination hc + hw

private lemma signed83_constant (hd : 2 ≤ d) :
    countConstant d * (((d : ℝ) + 2) / d) ≤ 88 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let x := ((d : ℝ) + 2) / d
  let r := Real.sqrt (2 * (d : ℝ) / (d + 2))
  have hx : x ≤ 2 := (div_le_iff₀ hd0).mpr (by linarith)
  have he : (r * x) ^ 2 = 2 * x := by
    unfold r x
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp <;> ring
  have hy : r * x ≤ 2 := by nlinarith only [hx, he, sq_nonneg (r * x - 2)]
  change (12 + 32 * r) * x ≤ 88
  linear_combination 12 * hx + 32 * hy

/-- Corollary 8.3. The first two hypotheses are our Theorem 3.2 and
Lemma 5.1. The axial input is our pre-minimization estimate in §8.
The remaining inputs are the scalar beta integral and the classical
one-dimensional interval count, including disconnected open sets. -/
theorem signedBound_proof (hHeat : HeatComparison) (hCount : CountError)
    (hAx : SignedAxialEstimate) (hβ : SignedBetaIntegrals)
    (hInterval : ∀ {U : Set (Euc 1)}, IsFiniteVolOpen U → ∀ {q : ℝ}, 0 < q →
      (dirichletCount U (q ^ 2) : ℝ) ≤ weylConst 0 1 * vol U * q) :
    SignedBound := by
  intro d hd U hU k σ hk hσ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have htime := timeScale_pos hd hσ hk
  have hD := loss_nonneg U htime.le
  rcases le_or_gt 1 σ with hs | hs
  · obtain ⟨hl, _, hu⟩ := hHeat hd hU hk hs
    constructor <;> linarith
  have hu : freq U σ k ≤ 32 * loss U (timeScale d σ k) := by
    rw [mul_comm (32 : ℝ), ← div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
    refine le_loss fun v hv => (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr ?_
    have hav := signed83_average hβ hd hU hk hσ hs (c := 1)
      (A := 32 * (∫ x in U, (1 - v x) ^ 2))
      (B := 32 * ((d : ℝ) * energy v / k ^ 2 / 12)) (by
        intro z hz _
        rw [one_mul]
        refine (signed83_test hAx hd hU hv (mul_pos hk (Real.sqrt_pos.mpr hz))).trans_eq ?_
        rw [mul_pow, Real.sq_sqrt hz.le]
        field_simp <;> ring)
    rw [one_mul] at hav
    refine hav.trans_eq ?_
    unfold cost timeScale
    field_simp <;> ring
  refine ⟨?_, hu⟩
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · have hav := signed83_average hβ hd hU hk hσ hs (c := -1) (A := 0) (B := 0) (by
      intro z hz _
      have hq := mul_pos hk (Real.sqrt_pos.mpr hz)
      have hL := weylConst_pos (σ := 0) le_rfl 1
      rw [neg_one_mul, zero_div, add_zero, neg_nonpos, signed83_zero, pow_one,
        sub_nonneg, div_le_iff₀ (mul_pos hL hq)]
      exact (hInterval hU hq).trans_eq (by ring))
    simp only [neg_one_mul, zero_mul, add_zero] at hav
    linarith
  obtain ⟨hl, _, hh⟩ := hHeat hd hU hk (le_refl (1 : ℝ))
  have hF := (loss_nonneg U (timeScale_pos hd zero_le_one hk).le).trans hl
  have hC : 0 ≤ countConstant d := by unfold countConstant; positivity
  let M := ((d : ℝ) + 2 * σ) / d
  let t := Real.sqrt M
  have hM : 1 ≤ M := (le_div_iff₀ hd0).mpr (by linarith)
  have hM0 : 0 < M := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr hM0
  have ht2 : t ^ 2 = M := Real.sq_sqrt hM0.le
  have htM : t ≤ M := by nlinarith [sq_nonneg (t - 1)]
  have hav := signed83_average hβ hd hU hk hσ hs (c := -1)
    (A := countConstant d * freq U 1 k * (t / 2))
    (B := countConstant d * freq U 1 k / (2 * t))
    (fun _ hz hz1 => signed83_lower_point hCount hd2 hU hk hF ht hz hz1)
  rw [neg_one_mul] at hav
  have hst : timeScale d σ k ≤ timeScale d 1 k := by
    unfold timeScale
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcomp := hh.trans (mul_le_mul_of_nonneg_left (loss_ratio U htime hst)
    (by norm_num : (0 : ℝ) ≤ 7))
  have hratio : timeScale d 1 k / timeScale d σ k * M = ((d : ℝ) + 2) / d := by
    unfold timeScale M
    have hds : 0 < (d : ℝ) + 2 * σ := by positivity
    field_simp <;> ring
  have hlow : -freq U σ k ≤ 616 * loss U (timeScale d σ k) := by
    calc
      -freq U σ k ≤ countConstant d * freq U 1 k * (t / 2) +
          countConstant d * freq U 1 k / (2 * t) * M := hav
      _ = countConstant d * freq U 1 k * t := by
        rw [← ht2]
        field_simp <;> ring
      _ ≤ countConstant d * freq U 1 k * M :=
        mul_le_mul_of_nonneg_left htM (mul_nonneg hC hF)
      _ ≤ countConstant d * (7 * (timeScale d 1 k / timeScale d σ k *
          loss U (timeScale d σ k))) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hC) hM0.le
      _ = 7 * (countConstant d * (((d : ℝ) + 2) / d)) * loss U (timeScale d σ k) := by
        rw [← hratio]
        ring
      _ ≤ 7 * 88 * loss U (timeScale d σ k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (signed83_constant hd2) (by norm_num)) hD
      _ = _ := by ring
  linarith only [hlow]

end Drum
end
