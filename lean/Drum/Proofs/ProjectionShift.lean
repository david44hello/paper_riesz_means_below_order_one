-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionFrame

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Modulation of a real test and passage to the form closure -/

open scoped FourierTransform

def phase (p x : Euc d) : ℂ := Real.fourierChar (-⟪x,p⟫)
def factor (c : ℂ) (p x : Euc d) : ℝ := 2 * (c * phase p x).re
def packet (c : ℂ) (p : Euc d) (f : Euc d → ℂ) (ξ : Euc d) :=
  c * f (p+ξ) + conj c * f (-p+ξ)

theorem phaseNeg (p x : Euc d) : phase (-p) x = conj (phase p x) := by
  simp [phase, Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

theorem phaseAdd (p q x : Euc d) : phase (p+q) x = phase p x * phase q x := by
  unfold phase
  rw [inner_add_right, Real.fourierChar_apply, Real.fourierChar_apply,
    Real.fourierChar_apply, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem factorTest {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (c : ℂ) (p : Euc d) :
    (fun x => factor c p x * v x) ∈ testFunctions U := by
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (factor c p) := by
    have hz : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => c * phase p x) := by
      unfold phase
      simp only [Real.fourierChar_apply]
      have ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc d => 2*Real.pi * -⟪x,p⟫) := by
        have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc d => ⟪x,p⟫) := by
          simp_rw [real_inner_comm p]
          exact (innerSL ℝ p).contDiff
        exact contDiff_const.mul hlin.neg
      have hb : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun x : Euc d => ((2*Real.pi * -⟪x,p⟫ : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ha
      exact contDiff_const.mul ((hb.mul contDiff_const).cexp)
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp hz)
  exact ⟨hc.mul hv.1, hv.2.1.mul_left, tsupport_mul_subset_right.trans hv.2.2⟩

theorem factorHat {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (c : ℂ) (p : Euc d) :
    testHat (fun x => factor c p x * v x) = packet c p (testHat v) := by
  funext ξ
  change 𝓕 (toC (fun x => factor c p x * v x)) ξ =
    c * 𝓕 (toC v) (p+ξ) + conj c * 𝓕 (toC v) (-p+ξ)
  have h1 := (phaseInt (toC_integrable hv) (p+ξ)).const_mul c
  have h2 := (phaseInt (toC_integrable hv) (-p+ξ)).const_mul (conj c)
  rw [hatApply, hatApply, hatApply, ← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change phase ξ x * (((factor c p x * v x : ℝ) : ℂ)) =
    c * (phase (p+ξ) x * (v x : ℂ)) + conj c * (phase (-p+ξ) x * (v x : ℂ))
  rw [Complex.ofReal_mul, factor, ← Complex.add_conj, map_mul, phaseAdd, phaseAdd, phaseNeg]
  ring

def modBound (c : ℂ) (p : Euc d) := ‖c‖ ^ 2 * (2+2*kinetic p)

theorem shiftSingle (c : ℂ) (p ξ : Euc d) (z : ℂ) :
    ‖W ξ • (c*z)‖ ^ 2 ≤ modBound c p * ‖W (p+ξ) • z‖ ^ 2 := by
  have h : 1 + kinetic ξ ≤ (2 + 2*kinetic p) * (1 + kinetic (p+ξ)) := by
    nlinarith only [kinBound p ξ, mul_nonneg
      (show 0 ≤ kinetic p from sq_nonneg _) (show 0 ≤ kinetic (p+ξ) from sq_nonneg _)]
  rw [Wnorm, Wnorm, norm_mul, mul_pow, modBound]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖z‖))]

theorem shiftSquare (c : ℂ) (p ξ : Euc d) (f : Euc d → ℂ) :
    ‖W ξ • packet c p f ξ‖ ^ 2 ≤ 2 * modBound c p *
      (‖W (p+ξ) • f (p+ξ)‖ ^ 2 + ‖W (-p+ξ) • f (-p+ξ)‖ ^ 2) := by
  let x := W ξ • (c * f (p+ξ))
  let y := W ξ • (conj c * f (-p+ξ))
  have h1 : ‖x‖ ^ 2 ≤ modBound c p * ‖W (p+ξ) • f (p+ξ)‖ ^ 2 := shiftSingle c p ξ _
  have h2 : ‖y‖ ^ 2 ≤ modBound c p * ‖W (-p+ξ) • f (-p+ξ)‖ ^ 2 := by
    have he : modBound (conj c) (-p) = modBound c p := by simp [modBound, kinetic]
    exact (shiftSingle (conj c) (-p) ξ _).trans_eq (by rw [he])
  have h3 : ‖x+y‖ ^ 2 ≤ 2*(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
      sq_nonneg (‖x‖ - ‖y‖)]
  rw [packet, smul_add]
  change ‖x+y‖ ^ 2 ≤ _
  linarith only [h1,h2,h3]

theorem packetInt {m : H d} {f : Euc d → ℂ} (hm : encodes m f) (hf : Measurable f)
    (c : ℂ) (p : Euc d) :
    MemLp (fun ξ => W ξ • packet c p f ξ) 2 ∧
    (∫ ξ, ‖W ξ • packet c p f ξ‖ ^ 2) ≤ 4 * modBound c p * ‖m‖ ^ 2 := by
  let g := fun ξ => 2 * modBound c p * (‖m (p+ξ)‖ ^ 2 + ‖m (-p+ξ)‖ ^ 2)
  have h1 := (squareInt m).comp_add_left p
  have h2 := (squareInt m).comp_add_left (-p)
  have hg' : Integrable (fun ξ => ‖m (p+ξ)‖ ^ 2 + ‖m (-p+ξ)‖ ^ 2) := h1.add h2
  have hg : Integrable g := hg'.const_mul _
  have hx : Measurable (fun ξ => W ξ • packet c p f ξ) := by
    unfold W kinetic packet
    fun_prop
  have hle : (fun ξ => ‖W ξ • packet c p f ξ‖ ^ 2) ≤ᵐ[volume] g := by
    filter_upwards [(measurePreserving_add_left volume p).quasiMeasurePreserving.ae hm,
      (measurePreserving_add_left volume (-p)).quasiMeasurePreserving.ae hm] with ξ hξ hξ'
    unfold g
    rw [hξ, hξ']
    exact shiftSquare c p ξ f
  have hi : Integrable (fun ξ => ‖W ξ • packet c p f ξ‖ ^ 2) := by
    refine hg.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hle] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hξ
  refine ⟨(memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mpr hi,
    (integral_mono_ae hi hg hle).trans_eq ?_⟩
  unfold g
  rw [integral_const_mul, integral_add h1 h2,
    integral_add_left_eq_self (fun ξ => ‖m ξ‖ ^ 2) p,
    integral_add_left_eq_self (fun ξ => ‖m ξ‖ ^ 2) (-p), squareEq]
  ring

theorem encodes_sub {m n : H d} {f g : Euc d → ℂ} (hm : encodes m f) (hn : encodes n g) :
    encodes (m-n) (fun ξ => f ξ - g ξ) := by
  filter_upwards [hm, hn, Lp.coeFn_sub m n] with ξ h1 h2 h3
  simp only [h3, Pi.sub_apply, h1, h2, smul_sub]

theorem packetDist {m n v w : H d} {f g : Euc d → ℂ}
    (hm : encodes m f) (hn : encodes n g) (hf : Measurable f) (hg : Measurable g)
    {c : ℂ} {p : Euc d} (hv : encodes v (packet c p f)) (hw : encodes w (packet c p g)) :
    ‖v-w‖ ≤ Real.sqrt (4 * modBound c p * ‖m-n‖ ^ 2) := by
  have hi := (packetInt (encodes_sub hm hn) (hf.sub hg) c p).2
  have he : ‖v-w‖ ^ 2 ≤ 4 * modBound c p * ‖m-n‖ ^ 2 := by
    rw [← squareEq]
    refine le_trans (le_of_eq ?_) hi
    apply integral_congr_ae
    filter_upwards [encodes_sub hv hw] with ξ hξ
    rw [hξ]
    simp only [packet]
    congr 3
    ring
  exact (Real.le_sqrt_of_sq_le he)

theorem modStable (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) (c : ℂ)
    (p : Euc d) : belongs (form U) (packet c p (profile hU m)) := by
  obtain ⟨v,hv⟩ := formSeq hm
  let w := fun n => (⟨_, factorTest (v n).property c p⟩ : testFunctions U)
  let b := fun n => liftCore U (w n)
  have hb (n : ℕ) : encodes (b n) (packet c p (testHat (v n).val)) := by
    rw [← factorHat (v n).property]
    exact liftEncodes (w n)
  have he := profileEncodes hU hm
  have hf := profileMeas hU hm
  obtain ⟨hi,_⟩ := packetInt he hf c p
  let z := hi.toLp _
  have hz : encodes z (packet c p (profile hU m)) := hi.coeFn_toLp
  refine ⟨z, ?_, hz⟩
  have hc : Tendsto b atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hv).pow 2
    have hl (n : ℕ) : ‖b n - z‖ ≤
        Real.sqrt (4 * modBound c p * ‖liftCore U (v n) - m‖ ^ 2) :=
      packetDist (liftEncodes (v n)) he (hatCont (toC_integrable (v n).property)).measurable
        hf (hb n) hz
    refine squeeze_zero (fun _ => norm_nonneg _) hl ?_
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.sqrt_zero] using (ht.const_mul (4 * modBound c p)).sqrt
  exact mem_closure_of_tendsto hc (Eventually.of_forall fun n =>
    LinearMap.mem_range_self (liftCore U) (w n))

end Projection

end Drum
end
