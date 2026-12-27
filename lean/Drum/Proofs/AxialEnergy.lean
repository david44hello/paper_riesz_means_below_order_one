-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialReal
public import Drum.Proofs.AxialKernel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

/- The componentwise differentiation and energy calculation are adapted
from the private core energy lemmas in Drum.Proofs.Spectrum. -/
private def complexTest {d : ℕ} (u : Euc d → ℝ) : Euc d → ℂ := fun x => (u x : ℂ)
private def waveEnergy {d : ℕ} (ξ : Euc d) : ℝ := (2 * Real.pi * ‖ξ‖) ^ 2
private lemma complexTest_smooth {d : ℕ} {u : Euc d → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (complexTest u) :=
  Complex.ofRealCLM.contDiff.comp hu

private lemma complexTest_compact {d : ℕ} {u : Euc d → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (complexTest u) :=
  hu.comp_left (g := Complex.ofRealCLM) (map_zero _)

private lemma complexTest_integrable {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    Integrable (complexTest u) volume :=
  (complexTest_smooth hu.1).continuous.integrable_of_hasCompactSupport (complexTest_compact hu.2.1)

private lemma complexTest_memLp {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    MemLp (complexTest u) 2 volume :=
  (complexTest_smooth hu.1).continuous.memLp_of_hasCompactSupport (complexTest_compact hu.2.1)

private lemma axial_partial {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ}
    (hu : u ∈ testFunctions U) (i : Fin d) (ξ : Euc d) :
    𝓕 (complexTest (pd i u)) ξ = (2 * Real.pi * ξ i * Complex.I) * 𝓕 (complexTest u) ξ := by
  have hi : Integrable (complexTest u) := complexTest_integrable hu
  have hd : Differentiable ℝ (complexTest u) := (complexTest_smooth hu.1).differentiable (by simp)
  have hf' : Integrable (fderiv ℝ (complexTest u)) :=
    ((complexTest_smooth hu.1).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((complexTest_compact hu.2.1).fderiv ℝ)
  have hpd_eq : complexTest (pd i u) = fun x => fderiv ℝ (complexTest u) x (EuclideanSpace.single i 1) := by
    ext x; unfold complexTest pd
    have h1 : fderiv ℝ (Complex.ofRealCLM ∘ u) x = Complex.ofRealCLM.comp (fderiv ℝ u x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hu.1.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
    change Complex.ofRealCLM (fderiv ℝ u x (EuclideanSpace.single i 1)) = _
    rw [show (fun x => (u x : ℂ)) = Complex.ofRealCLM ∘ u from rfl, h1]
    rfl
  rw [hpd_eq]
  have e : 𝓕 (fun x => fderiv ℝ (complexTest u) x (EuclideanSpace.single i 1)) ξ =
      𝓕 (fderiv ℝ (complexTest u)) ξ (EuclideanSpace.single i (1 : ℝ)) :=
    (Real.fourier_continuousLinearMap_apply (f := fderiv ℝ (complexTest u))
      (a := EuclideanSpace.single i (1 : ℝ)) (v := ξ) hf').symm
  have hin : innerSL ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i :=
    (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  rw [e, Real.fourier_fderiv hi hd hf', VectorFourier.fourierSMulRight_apply]
  refine (congrArg (fun r : ℝ => -(2 * (Real.pi : ℂ) * Complex.I) • (r • 𝓕 (complexTest u) ξ))
    (congrArg Neg.neg hin)).trans ?_
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]; ring

private lemma tsupport_pd_subset {d : ℕ} (i : Fin d) (u : Euc d → ℝ) :
    tsupport (pd i u) ⊆ tsupport u := by
  intro x hx
  by_contra hnot
  have hev : u =ᶠ[𝓝 x] (fun _ : Euc d => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
    by_contra hne0; exact hy (subset_tsupport u (Function.mem_support.mpr hne0))
  have hev_pd : pd i u =ᶠ[𝓝 x] (fun _ : Euc d => (0 : ℝ)) := by
    filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
    unfold pd; rw [hy, fderiv_const_apply]; simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev_pd) hx

private lemma axial_energy {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ}
    (hu : u ∈ testFunctions U) :
    Integrable (fun ξ => waveEnergy ξ * ‖𝓕 (complexTest u) ξ‖ ^ 2) ∧
      energy u = ∫ ξ, waveEnergy ξ * ‖𝓕 (complexTest u) ξ‖ ^ 2 := by
  have hpd_tf : ∀ i : Fin d, pd i u ∈ testFunctions U := fun i => by
    refine ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const,
      hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1), (tsupport_pd_subset i u).trans hu.2.2⟩
  have hpl : ∀ i : Fin d, Integrable (fun ξ => ‖𝓕 (complexTest (pd i u)) ξ‖ ^ 2) ∧
      ∫ ξ, ‖𝓕 (complexTest (pd i u)) ξ‖ ^ 2 = ∫ x, (pd i u x) ^ 2 := fun i => by
    have h := plancherel (complexTest_integrable (hpd_tf i)) (complexTest_memLp (hpd_tf i))
    refine ⟨h.1, h.2.trans (integral_congr_ae (ae_of_all _ fun x => ?_))⟩
    simp [complexTest]
  have hkin_eq : ∀ ξ : Euc d, waveEnergy ξ * ‖𝓕 (complexTest u) ξ‖ ^ 2 = ∑ i : Fin d, ‖𝓕 (complexTest (pd i u)) ξ‖ ^ 2 := by
    intro ξ
    have hterm : ∀ i : Fin d, ‖𝓕 (complexTest (pd i u)) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖𝓕 (complexTest u) ξ‖ ^ 2 := fun i => by
      have hc : (2 * (Real.pi : ℂ) * ((ξ i : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [axial_partial hu i ξ, hc, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    unfold waveEnergy
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hint_kin : Integrable (fun ξ => waveEnergy ξ * ‖𝓕 (complexTest u) ξ‖ ^ 2) := by
    simp_rw [hkin_eq]; exact integrable_finsetSum _ fun i _ => (hpl i).1
  refine ⟨hint_kin, ?_⟩
  simp_rw [hkin_eq]
  rw [integral_finsetSum _ fun i _ => (hpl i).1]
  unfold energy gradSq
  have hint_pd : ∀ i : Fin d, Integrable fun x => (pd i u x) ^ 2 := fun i => by
    have hsupp : HasCompactSupport (fun x => (pd i u x) ^ 2) :=
      (hpd_tf i).2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact ((hpd_tf i).1.continuous.pow 2).integrable_of_hasCompactSupport hsupp
  rw [integral_finsetSum _ fun i _ => hint_pd i]
  exact Finset.sum_congr rfl fun i _ => (hpl i).2.symm


variable {g : Euc d → ℝ}

theorem inj_mass (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) :
    ‖inj g hg‖^2 = mass g := by
  change ‖(inj g hg : CSpace d)‖^2 = _
  rw [← pow_eq,mass]
  apply integral_congr_ae
  filter_upwards [inj_coe hg] with p hp
  simp [hp]

theorem inj_energy (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) :
    Integrable (fun p => ‖rad p‖^2 * ‖hat d (inj g hg) p‖^2) ∧
      (∫ p, ‖rad p‖^2 * ‖hat d (inj g hg) p‖^2) = energy g := by
  have h := axial_energy hg
  have he : (fun ξ => waveEnergy ξ * ‖𝓕 (complexTest g) ξ‖^2) =ᵐ[volume]
      (fun p => ‖rad p‖^2 * ‖hat d (inj g hg) p‖^2) := by
    filter_upwards [inj_fourier hg] with p hp
    simp only [rad,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π),hp]
    rfl
  exact ⟨h.1.congr he, (integral_congr_ae he).symm.trans h.2.symm⟩

theorem weighted_test {a : Euc d → ℝ} (ha : Measurable a)
    (hbound : ∀ p, (a p)^2 ≤ 1 + ‖rad p‖^2)
    (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) :
    MemLp (fun p => (a p:ℂ)*hat d (inj g hg) p) 2 := by
  let v := hat d (inj g hg)
  have hm := (Complex.continuous_ofReal.measurable.comp ha).aestronglyMeasurable
    (μ := (volume : Measure (Euc d)))
  have hmeas : AEStronglyMeasurable (fun p => (a p:ℂ)*v p) volume :=
    hm.mul (Lp.memLp v).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine ((pow_int v).add (inj_energy hg).1).mono'
    ((hm.mul (Lp.memLp v).aestronglyMeasurable).norm.pow 2) ?_
  refine ae_of_all _ fun p => ?_
  simp only [Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Pi.add_apply]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right (hbound p) (sq_nonneg ‖v p‖)

theorem symbol_id (p : Euc d) :
    (hemi p)^2 - (excess p)^2 = 1 - ‖rad p‖^2 := by
  rcases le_total (‖rad p‖^2) 1 with h|h
  · rw [hemi,excess,Real.sq_sqrt (sub_nonneg.mpr h),
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [hemi,excess,Real.sq_sqrt (sub_nonneg.mpr h),
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem excess_bound (p : Euc d) : excess p ^ 2 ≤ 1 + ‖rad p‖^2 := by
  by_cases h : 1 ≤ ‖rad p‖^2
  · rw [excess, Real.sq_sqrt (sub_nonneg.mpr h)]; linarith
  · rw [excess,Real.sqrt_eq_zero_of_nonpos (by linarith : ‖rad p‖^2-1 ≤ 0)]
    nlinarith [sq_nonneg ‖rad p‖]

theorem high_bound (p : Euc d) : high p ^ 2 ≤ 1 + ‖rad p‖^2 := by
  rw [high,Real.sq_sqrt (by unfold excess; positivity)]
  nlinarith [excess_bound p, sq_nonneg (excess p-1),sq_nonneg ‖rad p‖]

end Axial
end Drum
end
