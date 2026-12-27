-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.FixedScale
public import Drum.Proofs.FixedTranslation
public import Drum.Proofs.FixedResolution

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-! # Theorem A1.1 for a fixed domain

`FixedScale` transports the smooth-core variational quantities and the
Gaussian obstacle. `FixedTranslation` proves the BV translation formula.
`FixedResolution` supplies the scalar spectral measure needed for heat
content. The sequence argument below specializes A1.2 to dilations. -/

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Positive sequences and normalization -/

def TranslationLimit : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → variation U < ⊤ →
    Tendsto (translation U) (𝓝[>] 0) (𝓝 (variation U).toReal)

theorem translationLimit_proof : TranslationLimit := by
  intro d hd U hU hv
  exact translation_limit (by omega) hU hv

theorem eventually_right_of_seq {p : ℝ → Prop}
    (H : ∀ u : ℕ → ℝ, (∀ i, 0 < u i) → Tendsto u atTop (𝓝[>] 0) →
      ∀ᶠ i in atTop, p (u i)) : ∀ᶠ h in 𝓝[>] (0 : ℝ), p h := by
  by_contra hn
  have hf : ∃ᶠ h in 𝓝[>] (0 : ℝ), ¬ p h := fun he => hn (by simpa using he)
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨u, hu, hall⟩ := exists_seq_forall_of_frequently (hf.and_eventually hp)
  obtain ⟨i, hi⟩ := (H u (fun i => (hall i).2) hu).exists
  exact (hall i).1 hi

theorem tendsto_right_of_seq {f : ℝ → ℝ} {a : ℝ}
    (H : ∀ u : ℕ → ℝ, (∀ i, 0 < u i) → Tendsto u atTop (𝓝[>] 0) →
      Tendsto (fun i => f (u i)) atTop (𝓝 a)) :
    Tendsto f (𝓝[>] 0) (𝓝 a) := by
  intro s hs
  exact eventually_right_of_seq (p := fun h => f h ∈ s) fun u hp hu => H u hp hu hs

theorem flat_zoom {P : ℝ} (hp : 0 < P)
    (ht : Tendsto (translation U) (𝓝[>] 0) (𝓝 P)) {u : ℕ → ℝ}
    (hu : ∀ i, 0 < u i) (h0 : Tendsto u atTop (𝓝[>] 0)) :
    Flat (fun i => zoom U (u i)) := by
  intro r hr
  have hr0 : Tendsto (fun i => u i * r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => mul_pos (hu i) hr⟩
    simpa using (tendsto_nhdsWithin_iff.mp h0).1.mul_const r
  have hl := (ht.comp hr0).div (ht.comp h0) hp.ne'
  rw [div_self hp.ne'] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [sizeAtOne_zoom (hu i), translation_zoom (hu i),
    mul_div_mul_left _ _ (mul_ne_zero (inv_ne_zero (pow_ne_zero d (hu i).ne')) (hu i).ne')]

/-- A lower bound in units of a varying denominator transfers even when the
quotients diverge to positive infinity. -/
theorem lower_of_div {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {a c : ℝ}
    (hc : 0 < c) (hg : Tendsto g l (𝓝 c))
    (hf : Lower l (fun i => f i / g i) a) : Lower l f (a * c) := by
  intro b hb
  obtain ⟨z, hbz, hza⟩ := exists_between ((div_lt_iff₀ hc).mpr hb)
  filter_upwards [hf z hza, hg.eventually (lt_mem_nhds hc),
    (hg.const_mul z).eventually (lt_mem_nhds ((div_lt_iff₀ hc).mp hbz))] with i hi hgi hzi
  exact le_trans (le_of_lt hzi) ((le_div_iff₀ hgi).mp hi)

theorem tendsto_div_iff {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {a c : ℝ}
    (hc : 0 < c) (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i => f i / g i) l (𝓝 a) ↔ Tendsto f l (𝓝 (a * c)) := by
  constructor
  · intro h
    refine (h.mul hg).congr' ?_
    filter_upwards [hg.eventually (lt_mem_nhds hc)] with i hi
    exact div_mul_cancel₀ _ (ne_of_gt hi)
  · intro h
    simpa only [mul_div_cancel_right₀ _ hc.ne'] using! h.div hg hc.ne'

/-- Transfer a moving bound and its equality condition via an arbitrary
positive denominator converging at zero. -/
theorem sharpAt_of_seq {f g : ℝ → ℝ} {a c : ℝ} {Q : Prop}
    (hc : 0 < c) (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (S : (ℕ → ℝ) → Prop)
    (hQ : Q ↔ ∀ u : ℕ → ℝ, (∀ i, 0 < u i) → Tendsto u atTop (𝓝[>] 0) → S u)
    (H : ∀ u : ℕ → ℝ, (∀ i, 0 < u i) → Tendsto u atTop (𝓝[>] 0) →
      SharpAt atTop (fun i => f (u i) / g (u i)) a (S u)) :
    SharpAt (𝓝[>] 0) f (a * c) Q := by
  refine ⟨lower_of_div hc hg (fun b hb => eventually_right_of_seq fun u hu h0 =>
    (H u hu h0).1 b hb), ?_⟩
  rw [← tendsto_div_iff hc hg, hQ]
  constructor
  · intro h u hu h0
    exact (H u hu h0).2.mp (h.comp h0)
  · intro h
    exact tendsto_right_of_seq fun u hu h0 => (H u hu h0).2.mpr (h u hu h0)

theorem fixedCracks_iff {P : ℝ} (hp : 0 < P) (hU : IsOpen U)
    (ht : Tendsto (translation U) (𝓝[>] 0) (𝓝 P)) :
    FixedCracks U ↔ ∀ u : ℕ → ℝ, (∀ i, 0 < u i) → Tendsto u atTop (𝓝[>] 0) →
      SmallCracks (fun i => zoom U (u i)) := by
  have he (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (h0 : Tendsto u atTop (𝓝[>] 0)) (τ : ℝ) :
      Tendsto (fun i => crackCost (zoom U (u i)) 1 τ / sizeAtOne (zoom U (u i))) atTop (𝓝 0) ↔
      Tendsto (fun i => crackCost U (u i) τ / u i) atTop (𝓝 0) := by
    have hn (i : ℕ) : crackCost (zoom U (u i)) 1 τ / sizeAtOne (zoom U (u i)) =
        crackCost U (u i) τ / u i / translation U (u i) := by
      rw [crackCost_zoom (hu i) hU, sizeAtOne_zoom (hu i), mul_assoc,
        mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero d (hu i).ne')), div_mul_eq_div_div]
    simp_rw [hn]
    simpa only [zero_mul] using! tendsto_div_iff (a := 0)
      (f := fun i => crackCost U (u i) τ / u i) hp (ht.comp h0)
  constructor
  · intro h u hu h0 τ htau hhalf
    exact (he u hu h0 τ).mpr ((h τ htau hhalf).comp h0)
  · intro h τ htau hhalf
    exact tendsto_right_of_seq fun u hu h0 => (he u hu h0 τ).mp (h u hu h0 τ htau hhalf)

theorem coeff_pos (q : Heat) : 0 < q.coeff 1 := by
  cases q <;> simp only [Heat.coeff] <;> positivity

theorem heat_value_zoom (hU : IsFiniteVolOpen U) (hh : 0 < h) {t : ℝ} (ht : 0 < t)
    (q : Heat) : q.value (zoom U h) t = (h ^ d)⁻¹ * q.value U (h ^ 2 * t) := by
  cases q with
  | trace => exact traceLoss_zoom hh hU ht.le
  | content =>
    obtain ⟨μ, hμ⟩ := exists_resolves hU
    exact contentLoss_zoom hh hU hμ ht
  | resolvent => exact loss_zoom hh hU.1 _

theorem moving_heat_one (hU : IsFiniteVolOpen U) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    (hm : MovingLimits (fun i => zoom U (u i))) (q : Heat) :
    SharpAt atTop (fun i => q.value U (u i ^ 2) / u i / (q.coeff 1 * translation U (u i))) 1
      (SmallCracks (fun i => zoom U (u i))) := by
  have he : normHeat (fun i => zoom U (u i)) q 1 =
      fun i => q.value U (u i ^ 2) / u i / (q.coeff 1 * translation U (u i)) := by
    funext i
    unfold normHeat
    rw [heat_value_zoom hU (hu i) one_pos, mul_one, sizeAtOne_zoom (hu i),
      show q.coeff 1 * ((u i ^ d)⁻¹ * u i * translation U (u i)) =
        (u i ^ d)⁻¹ * (u i * (q.coeff 1 * translation U (u i))) by ring,
      mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero d (hu i).ne')), div_mul_eq_div_div]
  rw [← he]
  exact ⟨hm.1 q 1 one_pos, hm.2.2.1 q 1 one_pos⟩

theorem moving_spectral_one (hU : IsFiniteVolOpen U) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    (hm : MovingLimits (fun i => zoom U (u i))) {σ : ℝ} (hσ : 0 < σ) :
    SharpAt atTop (fun i => deficit U σ (u i ^ 2)⁻¹ / u i / translation U (u i))
      (surfaceCoeff d σ) (SmallCracks (fun i => zoom U (u i))) := by
  have he : normSpectral (fun i => zoom U (u i)) σ 1 =
      fun i => deficit U σ (u i ^ 2)⁻¹ / u i / translation U (u i) := by
    funext i
    unfold normSpectral
    rw [Real.sqrt_one, one_mul, deficit_zoom (hu i) hU hσ, sizeAtOne_zoom (hu i),
      mul_assoc, mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero d (hu i).ne')), div_mul_eq_div_div]
  rw [← he]
  exact ⟨hm.2.1 σ 1 hσ one_pos, hm.2.2.2 σ 1 hσ one_pos⟩

/-! ### Scaling identities for local rank windows (A7) -/

theorem flat_zoom_of_variation (hd : 0 < d) (hU : IsFiniteVolOpen U)
    (hv : variation U < ⊤) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    (h0 : Tendsto u atTop (𝓝[>] 0)) : Flat (fun i => zoom U (u i)) :=
  flat_zoom (perimeter_pos hd hU hv) (translation_limit hd hU hv) hu h0

theorem dirichletEig_zoom (hh : 0 < h) (U : Set (Euc d)) (j : ℕ) :
    dirichletEig (zoom U h) j = h ^ 2 * dirichletEig U j :=
  eig_zoom hh U (j - 1)

theorem baseRank_zoom (hh : 0 < h) (U : Set (Euc d)) :
    baseRank (zoom U h) = (h ^ d)⁻¹ * baseRank U := by
  unfold baseRank
  rw [vol_zoom hh]
  ring

theorem boundaryShift_zoom (hd : 0 < d) (hh : 0 < h) (U : Set (Euc d))
    {x : ℝ} (hx : 0 ≤ x) :
    boundaryShift (zoom U h) (sizeAtOne (zoom U h)) x =
      boundaryShift U (translation U h) x := by
  have hp : 0 ≤ predict U x := by
    have hw := weylConst_pos (σ := 0) le_rfl d
    have hv : 0 ≤ vol U := ENNReal.toReal_nonneg
    unfold predict
    positivity
  have he : (h ^ 2) ^ (((d : ℝ) - 1) / 2) = h ^ d / h := by
    rw [← Real.rpow_natCast_mul hh.le, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_sub hh, Real.rpow_natCast, Real.rpow_one]
  unfold boundaryShift
  rw [predict_zoom hh U hd hx, sizeAtOne_zoom hh U, Real.mul_rpow (sq_nonneg _) hp, he]
  field_simp

theorem correctionRatio_zoom (hd : 0 < d) (hh : 0 < h) (U : Set (Euc d))
    {x : ℝ} (hx : 0 ≤ x) :
    correctionRatio (zoom U h) x =
      surfaceCoeff d 0 * translation U h / (vol U * Real.sqrt (predict U x)) := by
  unfold correctionRatio
  rw [predict_zoom hh U hd hx, sizeAtOne_zoom hh U, vol_zoom hh U, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hh.le]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

/-- Layer thickness for a window starting at the prescribed real rank. -/
def rankScale (U : Set (Euc d)) (N : ℝ) : ℝ := (baseRank U / N) ^ (1 / (d : ℝ))

theorem rankScale_pos (hU : IsFiniteVolOpen U) {N : ℝ} (hN : 0 < N) :
    0 < rankScale U N :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (weylConst_pos le_rfl d) hU.vol_pos) hN) _

theorem baseRank_rankScale (hd : 0 < d) (hU : IsFiniteVolOpen U) {N : ℝ} (hN : 0 < N) :
    baseRank (zoom U (rankScale U N)) = N := by
  have hb : 0 < baseRank U := mul_pos (weylConst_pos le_rfl d) hU.vol_pos
  rw [baseRank_zoom (rankScale_pos hU hN), rankScale, ← Real.rpow_mul_natCast (div_pos hb hN).le,
    one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0), Real.rpow_one]
  field_simp

theorem rankScale_limit (hd : 0 < d) (hU : IsFiniteVolOpen U) :
    Tendsto (rankScale U) atTop (𝓝[>] 0) := by
  have hp : 0 < 1 / (d : ℝ) := by positivity
  have ht : Tendsto (fun N : ℝ => baseRank U / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_gt_atTop (0 : ℝ)).mono fun N hN =>
    rankScale_pos hU hN⟩
  simpa only [Real.zero_rpow hp.ne'] using! ht.rpow_const (p := 1 / (d : ℝ)) (Or.inr hp.le)

theorem riesz_zoom (hh : 0 < h) (hU : IsFiniteVolOpen U) (σ E : ℝ) :
    riesz (zoom U h) σ E = (h ^ 2) ^ σ * riesz U σ ((h ^ 2)⁻¹ * E) := by
  by_cases hσ : σ = 0
  · simp only [riesz, hσ, ite_eq_left, Real.rpow_zero, one_mul, zoom,
      dirichletCount_dilateSet (inv_pos.mpr hh), inv_pow]
  simp only [riesz, ite_eq_right hσ, rieszMean_zoom hh hU]

theorem deficit_zoom_energy (hh : 0 < h) (hU : IsFiniteVolOpen U)
    {σ E : ℝ} (hσ : 0 ≤ σ) (hE : 0 < E) :
    deficit (zoom U h) σ E = (h ^ d)⁻¹ * deficit U σ ((h ^ 2)⁻¹ * E) := by
  unfold deficit
  rw [vol_zoom hh, riesz_zoom hh hU, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) hE.le,
    Real.inv_rpow (sq_nonneg _), Real.rpow_add (sq_pos_of_pos hh), rpow_sq_half hh,
    mul_sub]
  have hw := weylConst_pos hσ d
  field_simp

end Fixed

open Fixed in
/-- Theorem A1.1 from Theorem A1.2. At unit time and unit energy the
moving-domain normalizations are exactly the fixed-domain expressions
divided by the translation quotient and, for heat, the coefficient.
Every positive sequence tending to zero can be used in both directions. -/
theorem fixedBoundary_proof (hm : MovingBoundary) : FixedBoundary := by
  intro d hd U hU hv
  have hp' := perimeter_pos (by omega) hU hv
  have ht := translation_limit (by omega) hU hv
  have hQ := fixedCracks_iff hp' hU.1 ht
  have hmov (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (h0 : Tendsto u atTop (𝓝[>] 0)) :=
    (hm d hd).1 (fun i => zoom U (u i)) (fun i => isFiniteVolOpen_zoom hU (hu i))
      (flat_zoom hp' ht hu h0)
  constructor
  · intro q
    have hs := sharpAt_of_seq (f := fun h => q.value U (h ^ 2) / h)
      (a := 1) (mul_pos (coeff_pos q) hp') (ht.const_mul (q.coeff 1))
      (fun u => SmallCracks (fun i => zoom U (u i))) hQ
      (fun u hu h0 => moving_heat_one hU hu (hmov u hu h0) q)
    rwa [one_mul] at hs
  · intro σ hσ
    exact sharpAt_of_seq hp' ht _ hQ
      (fun u hu h0 => moving_spectral_one hU hu (hmov u hu h0) hσ)

end Drum
end
