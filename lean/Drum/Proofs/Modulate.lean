-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib
public import Drum.Defs.Trial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false

variable {d : ℕ} {U : Set (Euc d)} {w : Euc d → ℝ}

/-! ## Real components of the modulated Dirichlet trial

The momentum variable in `Trial.wave` uses the Fourier convention of
Mathlib. Consequently the phase is -2π⟪x,p⟫ and the kinetic energy is
(2π‖p‖)². We use both real components of the same complex exponential.
-/

private def tmPhase (p : Euc d) : Euc d →L[ℝ] ℝ :=
  (-(2 * Real.pi)) • innerSL ℝ p

private def tmCosTest (p : Euc d) (v : Euc d → ℝ) (x : Euc d) : ℝ :=
  Real.cos (tmPhase p x) * v x

private def tmSinTest (p : Euc d) (v : Euc d → ℝ) (x : Euc d) : ℝ :=
  Real.sin (tmPhase p x) * v x

private lemma tmPhase_apply (p x : Euc d) :
    tmPhase p x = -(2 * Real.pi) * inner ℝ x p := by
  change -(2 * Real.pi) * inner ℝ p x = _
  rw [real_inner_comm]

private lemma tmPhase_single (p : Euc d) (i : Fin d) :
    tmPhase p (EuclideanSpace.single i 1) = -(2 * Real.pi) * p i := by
  have hi : innerSL ℝ p (EuclideanSpace.single i (1 : ℝ)) = p i :=
    (EuclideanSpace.inner_single_right i (1 : ℝ) p).trans (by simp)
  change -(2 * Real.pi) * innerSL ℝ p (EuclideanSpace.single i 1) = _
  rw [hi]

private lemma tmPhase_sq_sum (p : Euc d) :
    (∑ i : Fin d, tmPhase p (EuclideanSpace.single i 1) ^ 2) =
      Trial.kinetic p := by
  have hn : (∑ i : Fin d, p i ^ 2) = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  calc
    (∑ i : Fin d, tmPhase p (EuclideanSpace.single i 1) ^ 2) =
        ∑ i : Fin d, (2 * Real.pi) ^ 2 * p i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tmPhase_single, mul_pow, neg_sq]
    _ = Trial.kinetic p := by
      rw [← Finset.mul_sum, hn, Trial.kinetic, ← mul_pow]

/-- Multiplication by a smooth scalar preserves the support condition
on the real form core. No boundedness of the open set is needed. -/
private lemma tmTest_mul (hw : w ∈ testFunctions U)
    {a : Euc d → ℝ} (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a) :
    (fun x => a x * w x) ∈ testFunctions U := by
  have hs : tsupport (fun x => a x * w x) ⊆ tsupport w := by
    apply closure_mono
    intro x hx
    change a x * w x ≠ 0 at hx
    change w x ≠ 0
    exact right_ne_zero_of_mul hx
  have hk : IsCompact (tsupport w) := hw.2.1
  exact ⟨ha.mul hw.1, hk.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hw.2.2⟩

private lemma tmCos_mem (hw : w ∈ testFunctions U) (p : Euc d) :
    tmCosTest p w ∈ testFunctions U :=
  tmTest_mul hw (tmPhase p).contDiff.cos

private lemma tmSin_mem (hw : w ∈ testFunctions U) (p : Euc d) :
    tmSinTest p w ∈ testFunctions U :=
  tmTest_mul hw (tmPhase p).contDiff.sin

/-! ## Absolute integrability on the form core -/

private lemma tmSq_integrable (hw : w ∈ testFunctions U) :
    Integrable (fun x => w x ^ 2) := by
  have hc : Continuous (fun x => w x ^ 2) := hw.1.continuous.pow 2
  exact hc.integrable_of_hasCompactSupport
    (hw.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

private lemma tmGrad_integrable (hw : w ∈ testFunctions U) :
    Integrable (gradSq w) := by
  unfold gradSq
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i w) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hw.1.continuous_fderiv (by simp))
  have hs : HasCompactSupport (pd i w) :=
    hw.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact (show Continuous (fun x => pd i w x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

/-- The L² product estimate, using the elementary Cauchy--Schwarz
bound 2|ab| ≤ |a|² + |b|² before integration. -/
private lemma tmL2_product {g v : Euc d → ℝ}
    (hg : MemLp g 2) (hv : MemLp v 2) :
    Integrable (fun x => g x * v x) := by
  have ig := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have iv := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hm : AEStronglyMeasurable (fun x => g x * v x) volume :=
    hg.aestronglyMeasurable.mul hv.aestronglyMeasurable
  refine ((ig.add iv).div_const 2).mono' hm ?_
  filter_upwards with x
  change ‖g x * v x‖ ≤ (‖g x‖ ^ 2 + ‖v x‖ ^ 2) / 2
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖g x‖ - ‖v x‖)]

private lemma tmComplex_product {g : Euc d → ℝ}
    (hg : MemLp g 2) (hw : w ∈ testFunctions U) :
    Integrable (fun x => ((g x * w x : ℝ) : ℂ)) := by
  have hw₂ : MemLp w 2 :=
    hw.1.continuous.memLp_of_hasCompactSupport hw.2.1
  have hi := tmL2_product hg hw₂
  have hm : AEStronglyMeasurable (fun x => ((g x * w x : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.measurable.comp_aemeasurable
      hi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine hi.norm.mono' hm ?_
  filter_upwards with x
  exact le_of_eq (Complex.norm_real (g x * w x))

/-! ## Fourier coefficients of the real tests -/

private lemma tmFourier_char (p x : Euc d) :
    (Real.fourierChar (-inner ℝ x p) : ℂ) =
      Complex.exp ((tmPhase p x : ℂ) * Complex.I) := by
  rw [Real.fourierChar_apply, tmPhase_apply]
  apply congrArg Complex.exp
  push_cast
  ring

private lemma tmFourier_kernel (g v : Euc d → ℝ) (p x : Euc d) :
    Real.fourierChar (-inner ℝ x p) • ((g x * v x : ℝ) : ℂ) =
      ((g x * tmCosTest p v x : ℝ) : ℂ) +
        ((g x * tmSinTest p v x : ℝ) : ℂ) * Complex.I := by
  rw [Circle.smul_def, tmFourier_char]
  simp only [smul_eq_mul, Complex.exp_mul_I, tmCosTest, tmSinTest,
    Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Split the Fourier integral itself. Both summands are absolutely
integrable by the L² product estimate applied to the modulated tests. -/
private lemma tmFourier_split {g : Euc d → ℝ}
    (hg : MemLp g 2) (hw : w ∈ testFunctions U) (p : Euc d) :
    FourierTransform.fourier (fun x => ((g x * w x : ℝ) : ℂ)) p =
      (l2Inner g (tmCosTest p w) : ℂ) +
        (l2Inner g (tmSinTest p w) : ℂ) * Complex.I := by
  have hc := tmComplex_product hg (tmCos_mem hw p)
  have hs := tmComplex_product hg (tmSin_mem hw p)
  calc
    FourierTransform.fourier (fun x => ((g x * w x : ℝ) : ℂ)) p =
        ∫ x, Real.fourierChar (-inner ℝ x p) • ((g x * w x : ℝ) : ℂ) := by
      rfl
    _ = ∫ x, (((g x * tmCosTest p w x : ℝ) : ℂ) +
          ((g x * tmSinTest p w x : ℝ) : ℂ) * Complex.I) :=
      integral_congr_ae (ae_of_all _ fun x => tmFourier_kernel g w p x)
    _ = _ := by
      unfold l2Inner
      rw [integral_add hc (hs.mul_const Complex.I), integral_mul_const,
        integral_complex_ofReal, integral_complex_ofReal]

private lemma tmComplex_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re] at hr
  rw [← hr]
  ring

private lemma tmWave_split {g : Euc d → ℝ}
    (hg : MemLp g 2) (hw : w ∈ testFunctions U) (p : Euc d) :
    Trial.wave g w p =
      l2Inner g (tmCosTest p w) ^ 2 + l2Inner g (tmSinTest p w) ^ 2 := by
  let z := FourierTransform.fourier (fun x => ((g x * w x : ℝ) : ℂ)) p
  have hz : z = (l2Inner g (tmCosTest p w) : ℂ) +
      (l2Inner g (tmSinTest p w) : ℂ) * Complex.I :=
    tmFourier_split hg hw p
  have hr : z.re = l2Inner g (tmCosTest p w) := by
    rw [hz]
    simp [Complex.mul_re]
  have hi : z.im = l2Inner g (tmSinTest p w) := by
    rw [hz]
    simp [Complex.mul_im]
  change ‖z‖ ^ 2 = _
  rw [tmComplex_sq, hr, hi]

/-! ## Mass and energy of the two real components -/

private lemma tmMass_point (p : Euc d) (v : Euc d → ℝ) (x : Euc d) :
    tmCosTest p v x ^ 2 + tmSinTest p v x ^ 2 = v x ^ 2 := by
  unfold tmCosTest tmSinTest
  linear_combination (v x ^ 2) * Real.sin_sq_add_cos_sq (tmPhase p x)

private lemma tmMass_sum (hw : w ∈ testFunctions U) (p : Euc d) :
    mass (tmCosTest p w) + mass (tmSinTest p w) = mass w := by
  unfold mass
  rw [← integral_add (tmSq_integrable (tmCos_mem hw p))
    (tmSq_integrable (tmSin_mem hw p))]
  exact integral_congr_ae (ae_of_all _ fun x => tmMass_point p w x)

/-- The chain and product rules along a coordinate axis. The linear
phase has the same differential at every point. -/
private lemma tmPd_product (hw : w ∈ testFunctions U)
    (p x : Euc d) (i : Fin d) {a : ℝ → ℝ} {a' : ℝ}
    (ha : HasDerivAt a a' (tmPhase p x)) :
    pd i (fun y => a (tmPhase p y) * w y) x =
      a (tmPhase p x) * pd i w x +
        a' * (tmPhase p (EuclideanSpace.single i 1) * w x) := by
  have hw' : HasFDerivAt w (fderiv ℝ w x) x :=
    (hw.1.differentiable (by simp) x).hasFDerivAt
  have ha' : HasFDerivAt a ((ContinuousLinearMap.id ℝ ℝ).smulRight a')
      (tmPhase p x) := ha
  have hcomp := ha'.comp x (tmPhase p).hasFDerivAt
  have hmul := hcomp.smul hw'
  refine (congrArg (fun L : Euc d →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1)) hmul.fderiv).trans ?_
  simp [pd, smul_eq_mul] <;> ring

private lemma tmRotation_sq (t a b : ℝ) :
    (Real.cos t * a + -Real.sin t * b) ^ 2 +
      (Real.sin t * a + Real.cos t * b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t

/-- The mixed terms cancel separately in every coordinate. -/
private lemma tmPd_sq_sum (hw : w ∈ testFunctions U)
    (p x : Euc d) (i : Fin d) :
    pd i (tmCosTest p w) x ^ 2 + pd i (tmSinTest p w) x ^ 2 =
      pd i w x ^ 2 + tmPhase p (EuclideanSpace.single i 1) ^ 2 * w x ^ 2 := by
  have hc := tmPd_product hw p x i (Real.hasDerivAt_cos (tmPhase p x))
  have hs := tmPd_product hw p x i (Real.hasDerivAt_sin (tmPhase p x))
  unfold tmCosTest tmSinTest
  rw [hc, hs, tmRotation_sq, mul_pow]

private lemma tmGrad_sum (hw : w ∈ testFunctions U) (p x : Euc d) :
    gradSq (tmCosTest p w) x + gradSq (tmSinTest p w) x =
      gradSq w x + Trial.kinetic p * w x ^ 2 := by
  unfold gradSq
  rw [← Finset.sum_add_distrib, ← tmPhase_sq_sum p, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => tmPd_sq_sum hw p x i

private lemma tmEnergy_sum (hw : w ∈ testFunctions U) (p : Euc d) :
    energy (tmCosTest p w) + energy (tmSinTest p w) =
      energy w + Trial.kinetic p * mass w := by
  have hc := tmGrad_integrable (tmCos_mem hw p)
  have hs := tmGrad_integrable (tmSin_mem hw p)
  have hg := tmGrad_integrable hw
  have hm := tmSq_integrable hw
  unfold energy mass
  rw [← integral_add hc hs, ← integral_const_mul,
    ← integral_add hg (hm.const_mul (Trial.kinetic p))]
  exact integral_congr_ae (ae_of_all _ fun x => tmGrad_sum hw p x)

/-! ## Spectral expansion of the modulated trial

The sole spectral input is `Trial.Expansion U φ` already quantified in
the claim. It gives the classical mass and Dirichlet form expansions
for real smooth compactly supported tests. The modulation identities
above require no spectral assumptions.
-/

/-- The plane-wave mass and energy identities used in the upper bound
of Theorem 3.2. Add the two real spectral expansions term by term. -/
theorem modulation_proof : Trial.Modulation := by
  intro d U φ hφ w hw p
  obtain ⟨hcm, hce⟩ := hφ.2 (tmCosTest p w) (tmCos_mem hw p)
  obtain ⟨hsm, hse⟩ := hφ.2 (tmSinTest p w) (tmSin_mem hw p)
  have hcoeff (j : ℕ) : Trial.wave (φ j) w p =
      l2Inner (φ j) (tmCosTest p w) ^ 2 +
        l2Inner (φ j) (tmSinTest p w) ^ 2 :=
    tmWave_split (hφ.1 j).1 hw p
  have hmass := hcm.add hsm
  have henergy := hce.add hse
  rw [tmMass_sum hw p] at hmass
  rw [tmEnergy_sum hw p] at henergy
  constructor
  · simp_rw [hcoeff]
    exact hmass
  · simp_rw [hcoeff, mul_add]
    exact henergy

/-- The corresponding signed Rayleigh expansion before discarding
the negative terms in the plane-wave trial argument. -/
theorem modulation_rayleigh {φ : ℕ → Euc d → ℝ}
    (hφ : Trial.Expansion U φ) (hw : w ∈ testFunctions U)
    (p : Euc d) (E : ℝ) :
    HasSum (fun j => (E - dirichletEig0 U j) * Trial.wave (φ j) w p)
      ((E - Trial.kinetic p) * mass w - energy w) := by
  obtain ⟨hm, he⟩ := modulation_proof hφ w hw p
  have h := (hm.mul_left E).sub he
  have hr : (E - Trial.kinetic p) * mass w - energy w =
      E * mass w - (energy w + Trial.kinetic p * mass w) := by ring
  rw [hr]
  simp_rw [sub_mul]
  exact h

end Drum
end
