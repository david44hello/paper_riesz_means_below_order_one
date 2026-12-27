-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Sign
public import Drum.Proofs.Layer

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
## The beta integrals for Corollary 8.3

We construct the probability measure with density `σ * (1 - z) ^ (σ - 1)`
on the unit interval. The closed upper tails are the scalar Riesz layers.
The power moments follow from Euler's beta integral.

In particular the moment calculation allows negative exponents strictly
above `-1`. This includes the exponent `d / 2 - 1` used in dimension one.
-/

variable {σ p : ℝ}

/-- The density relative to Lebesgue measure restricted to the unit interval. -/
private def sbi83Density (σ z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (layer σ 1 z)

/-- The unweighted probability law used in the spectral layer calculation. -/
private def sbi83Law (σ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity (sbi83Density σ)

private lemma sbi83Density_measurable (σ : ℝ) :
    Measurable (sbi83Density σ) := by
  unfold sbi83Density layer
  fun_prop

private lemma sbi83Density_real (hσ : 0 < σ) {z : ℝ}
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    (sbi83Density σ z).toReal = layer σ 1 z := by
  have hn : 0 ≤ layer σ 1 z :=
    mul_nonneg hσ.le (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
  exact ENNReal.toReal_ofReal hn

/-- Restricting the base measure before introducing the density gives
the required almost-everywhere support, including exclusion of zero. -/
private lemma sbi83_support (σ : ℝ) :
    ∀ᵐ z ∂sbi83Law σ, z ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_iff]
  change sbi83Law σ (Set.Ioc (0 : ℝ) 1)ᶜ = 0
  unfold sbi83Law
  rw [withDensity_apply]
  · rw [Measure.restrict_restrict measurableSet_Ioc.compl]
    simp
  · exact measurableSet_Ioc.compl

/-- Express integration against the constructed law as an ordinary
interval integral. The density is finite everywhere, so the change of
measure formula applies also before proving integrability of a moment. -/
private lemma sbi83_integral (hσ : 0 < σ) (f : ℝ → ℝ) :
    (∫ z, f z ∂sbi83Law σ) =
      ∫ z in (0 : ℝ)..1, layer σ 1 z * f z := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold sbi83Law
  calc
    _ = ∫ z in Set.Ioc (0 : ℝ) 1,
        (sbi83Density σ z).toReal • f z := by
      apply integral_withDensity_eq_integral_toReal_smul
      · exact sbi83Density_measurable σ
      · simp [sbi83Density, ENNReal.ofReal_lt_top]
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      change (sbi83Density σ z).toReal • f z = layer σ 1 z * f z
      rw [sbi83Density_real hσ hz, smul_eq_mul]

/-- The closed upper tail is exactly the scalar layer cut proved in
`Drum.Proofs.Layer`. This also covers cuts at and beyond the endpoint. -/
private lemma sbi83_tail (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ z, (if a ≤ z then (1 : ℝ) else 0) ∂sbi83Law σ) =
      (max (1 - a) 0) ^ σ := by
  rw [sbi83_integral hσ]
  refine Eq.trans ?_ (layer_cut hσ zero_lt_one ha)
  refine intervalIntegral.integral_congr fun z _ => ?_
  by_cases hz : a ≤ z
  · simp [Set.indicator, hz]
  · simp [Set.indicator, hz]

/-- The cut at zero has integral one because the law is supported
on positive arguments. -/
private lemma sbi83_mass (hσ : 0 < σ) :
    (∫ _z : ℝ, (1 : ℝ) ∂sbi83Law σ) = 1 := by
  have ht := sbi83_tail hσ (a := 0) le_rfl
  rw [sub_zero, max_eq_left zero_le_one, Real.one_rpow] at ht
  have he :
      (fun z : ℝ => if 0 ≤ z then (1 : ℝ) else 0) =ᵐ[sbi83Law σ]
        (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [sbi83_support σ] with z hz
    exact if_pos hz.1.le
  rw [integral_congr_ae he] at ht
  exact ht

/-- Recover the extended-real total mass from its positive real value. -/
private lemma sbi83_probability (hσ : 0 < σ) :
    IsProbabilityMeasure (sbi83Law σ) := by
  have hm := sbi83_mass hσ
  rw [integral_const, smul_eq_mul, mul_one] at hm
  change (sbi83Law σ Set.univ).toReal = 1 at hm
  have hfin : sbi83Law σ Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hm
    exact zero_ne_one hm
  constructor
  rw [← ENNReal.ofReal_toReal hfin, hm, ENNReal.ofReal_one]

/- The real beta integral below follows the argument of `Layer.lean`,
adapted there from Dave Goel, Pólya's bound for sums of Dirichlet
eigenvalues, PolyaSums/Proofs/ElemCalculus.lean, Apache-2.0.

The cited classical identity is Mathlib's
`Complex.betaIntegral_eq_Gamma_mul_div`.
-/

/-- On the closed unit interval both bases of the real powers are
nonnegative, so their complexifications agree with complex powers. -/
private lemma sbi83_cast_kernel (s t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) =
      (x : ℂ) ^ ((s : ℂ) - 1) *
        (1 - (x : ℂ)) ^ ((t : ℂ) - 1) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]

/-- Euler's beta integral on the unit interval for arbitrary positive
real parameters, including two potentially singular endpoints. -/
private lemma sbi83_unit_beta {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)) =
      Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  have hb := Complex.betaIntegral_scaled (s : ℂ) (t : ℂ)
    (show (0 : ℝ) < 1 from zero_lt_one)
  rw [Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ)
    (by simpa using hs) (by simpa using ht)] at hb
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hb
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← intervalIntegral.integral_ofReal]
  refine Eq.trans ?_ hb
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact sbi83_cast_kernel s t hx

/-- The real exponent `p` corresponds to the first beta parameter
`1 + p`. The prefactor `σ` shifts the second gamma factor by one. -/
private lemma sbi83_layer_moment (hσ : 0 < σ) (hp : -1 < p) :
    (∫ z in (0 : ℝ)..1, layer σ 1 z * z ^ p) =
      Real.Gamma (1 + p) * Real.Gamma (1 + σ) /
        Real.Gamma (1 + σ + p) := by
  have hs : 0 < 1 + p := by linarith
  have hgamma : Real.Gamma (1 + σ) = σ * Real.Gamma σ := by
    rw [add_comm 1 σ, Real.Gamma_add_one hσ.ne']
  calc
    _ = σ * ∫ z in (0 : ℝ)..1,
        z ^ ((1 + p) - 1) * (1 - z) ^ (σ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp [layer]
      rw [add_sub_cancel_left]
      ring
    _ = σ * (Real.Gamma (1 + p) * Real.Gamma σ /
        Real.Gamma (1 + p + σ)) := by
      rw [sbi83_unit_beta hs hσ]
    _ = _ := by
      rw [show 1 + p + σ = 1 + σ + p by ring, hgamma]
      ring

/-- Positivity of the evaluated integral also proves integrability.
Indeed the Bochner integral of a nonintegrable function is zero.
This argument covers the singular powers with `-1 < p < 0`. -/
private lemma sbi83_moment (hσ : 0 < σ) (hp : -1 < p) :
    Integrable (fun z : ℝ => z ^ p) (sbi83Law σ) ∧
      (∫ z, z ^ p ∂sbi83Law σ) =
        Real.Gamma (1 + p) * Real.Gamma (1 + σ) /
          Real.Gamma (1 + σ + p) := by
  have he : (∫ z, z ^ p ∂sbi83Law σ) =
      Real.Gamma (1 + p) * Real.Gamma (1 + σ) /
        Real.Gamma (1 + σ + p) := by
    rw [sbi83_integral hσ, sbi83_layer_moment hσ hp]
  have hpos : 0 < Real.Gamma (1 + p) * Real.Gamma (1 + σ) /
      Real.Gamma (1 + σ + p) := by
    exact div_pos
      (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  exact hpos.ne' he.symm

/-- The scalar probability law, closed tails and all power moments
required for the signed deficit comparison in Corollary 8.3.
The construction works for every positive order. -/
theorem signedBetaIntegrals_proof : SignedBetaIntegrals := by
  intro σ hσ _
  refine ⟨sbi83Law σ, sbi83_probability hσ, sbi83_support σ, ?_, ?_⟩
  · intro a ha
    exact sbi83_tail hσ ha
  · intro p hp
    exact sbi83_moment hσ hp

end Drum
end
