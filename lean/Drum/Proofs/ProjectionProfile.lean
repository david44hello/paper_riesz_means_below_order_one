-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionWeak

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Continuous representatives on the form closure -/

open scoped FourierTransform

theorem lowOf {m : H d} {f : Euc d → ℂ} (hm : encodes m f) :
    (low m : Euc d → ℂ) =ᵐ[volume] f := by
  filter_upwards [hm, lowEq m] with ξ hξ he
  rw [he, hξ, inv_smul_smul₀ (Wpos ξ).ne']

theorem lowLE (m : H d) : ‖low m‖ ≤ ‖m‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← squareEq, ← squareEq]
  apply integral_mono_ae (squareInt _) (squareInt _)
  filter_upwards [lowEq m] with ξ he
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Wpos ξ)).le]
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr (Wpos ξ)).le (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (Winv ξ)) 2

def lowL (d : ℕ) : H d →L[ℝ] H d where
  toFun := low
  map_add' := by
    intro m n
    apply Lp.ext
    filter_upwards [Lp.coeFn_add m n, lowEq m, lowEq n, lowEq (m+n),
      Lp.coeFn_add (low m) (low n)] with ξ he h1 h2 h3 h4
    simp only [he, h3, h4, Pi.add_apply, h1, h2, smul_add]
  map_smul' := by
    intro c m
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c m, lowEq m, lowEq (c • m),
      Lp.coeFn_smul c (low m)] with ξ he h1 h2 h3
    simp only [RingHom.id_apply, he, h2, h3, Pi.smul_apply, h1, smul_comm c]
  cont := lowCont

theorem testMem {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    MemLp (fun ξ => W ξ • testHat v ξ) 2 := by
  have hm : Measurable (testHat v) := (hatCont (toC_integrable hv)).measurable
  apply (memLp_two_iff_integrable_sq_norm (Measurable.aestronglyMeasurable
    (by unfold W kinetic; fun_prop))).mpr
  simp only [Wnorm, add_mul, one_mul]
  exact (plancherel_core (toC_integrable hv) (toC_memLp hv)).1.add (energy_eq_fourier hv).1

def liftCore (U : Set (Euc d)) : testFunctions U →ₗ[ℝ] H d where
  toFun v := (testMem v.property).toLp _
  map_add' := by
    intro v w
    have h1 := toC_integrable v.property
    have h2 := toC_integrable w.property
    have he : testHat (v+w : testFunctions U).val = testHat v.val + testHat w.val := by
      funext ξ
      change 𝓕 (toC (v.val + w.val)) ξ = 𝓕 (toC v.val) ξ + 𝓕 (toC w.val) ξ
      have e : toC (v.val + w.val) = toC v.val + toC w.val := by ext; simp [toC]
      simp only [e, hatApply, Pi.add_apply, smul_add]
      exact integral_add (phaseInt h1 ξ) (phaseInt h2 ξ)
    apply Lp.ext
    filter_upwards [(testMem v.property).coeFn_toLp, (testMem w.property).coeFn_toLp,
      (testMem (v+w).property).coeFn_toLp, Lp.coeFn_add ((testMem v.property).toLp _)
      ((testMem w.property).toLp _)] with ξ h1 h2 h3 h4
    rw [h3, h4]
    simp only [he, Pi.add_apply, h1, h2, smul_add]
  map_smul' := by
    intro c v
    have he : testHat (c • v : testFunctions U).val = c • testHat v.val := by
      funext ξ
      have e : toC (c • v.val) = c • toC v.val := by
        ext
        simp [toC, Complex.real_smul]
      change 𝓕 (toC (c • v.val)) ξ = c • 𝓕 (toC v.val) ξ
      simp only [e, hatApply, Pi.smul_apply, ← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [Circle.smul_def, Complex.real_smul, mul_left_comm]
    apply Lp.ext
    filter_upwards [(testMem v.property).coeFn_toLp,
      (testMem (c • v).property).coeFn_toLp, Lp.coeFn_smul c ((testMem v.property).toLp _)]
      with ξ h1 h2 h3
    rw [h2, RingHom.id_apply, h3]
    simp only [he, Pi.smul_apply, h1, smul_comm c]

theorem liftEncodes (v : testFunctions U) : encodes (liftCore U v) (testHat v) :=
  (testMem v.property).coeFn_toLp

def form (U : Set (Euc d)) := (LinearMap.range (liftCore U)).topologicalClosure

theorem formDense (U : Set (Euc d)) : (form U : Set (H d)) ⊆ closure (coreSet U) := by
  apply closure_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨v.val, v.property, liftEncodes v⟩

theorem formSeq {m : H d} (hm : m ∈ form U) :
    ∃ v : ℕ → testFunctions U, Tendsto (fun n => liftCore U (v n)) atTop (𝓝 m) := by
  obtain ⟨g, hg, hgt⟩ := mem_closure_iff_seq_limit.mp
    (show m ∈ closure (LinearMap.range (liftCore U) : Set (H d)) from hm)
  choose v hv using (show ∀ n, ∃ v, liftCore U v = g n from hg)
  exact ⟨v, by simp_rw [hv]; exact hgt⟩

theorem form_weak {f : ℕ → H d} {m : H d} (hf : ∀ n, f n ∈ form U)
    (h : WeakLimit f m) : m ∈ form U := by
  have hm : m ∈ (form U)ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have he : Tendsto (fun n => ⟪z, f n⟫) atTop (𝓝 ⟪z,m⟫) := h (innerSL ℝ z)
    refine tendsto_nhds_unique he ?_
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      change (0:ℝ) = ⟪z,f n⟫
      rw [real_inner_comm]
      exact ((Submodule.mem_orthogonal _ _).mp hz _ (hf n)).symm
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hm
  change m ∈ closure (form U : Set (H d)) at hm
  have hc : IsClosed (form U : Set (H d)) := (LinearMap.range (liftCore U)).isClosed_topologicalClosure
  rwa [hc.closure_eq] at hm

/-! The shifted transform of the indicator represents evaluation. -/

def planeU (U : Set (Euc d)) (p x : Euc d) :=
  Real.fourierChar ⟪x,p⟫ • indicatorU U x

theorem planeNorm (U : Set (Euc d)) (p x : Euc d) :
    ‖planeU U p x‖ = ‖indicatorU U x‖ := by
  simp [planeU, Circle.smul_def]

theorem planeInt (hU : IsFiniteVolOpen U) (p : Euc d) : Integrable (planeU U p) := by
  unfold planeU
  simpa using phaseInt (indicatorInt hU) (-p)

theorem planeMem (hU : IsFiniteVolOpen U) (p : Euc d) : MemLp (planeU U p) 2 :=
  (indicatorLp hU).mono (planeInt hU p).aestronglyMeasurable
    (Eventually.of_forall fun x => (planeNorm U p x).le)

theorem planeHat (hU : IsFiniteVolOpen U) (p ξ : Euc d) :
    𝓕 (planeU U p) ξ = P U (ξ-p) := by
  rw [← hatP hU, hatApply, hatApply]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [inner_sub_right]
  simp only [planeU, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

def planeVector (hU : IsFiniteVolOpen U) (p : Euc d) : H d :=
  𝓕 ((planeMem hU p).toLp _)

theorem planeVectorAE (hU : IsFiniteVolOpen U) (p : Euc d) :
    ∀ᵐ ξ, planeVector hU p ξ = P U (ξ-p) := by
  filter_upwards [toLp_fourier_ae_core (planeInt hU p) (planeMem hU p)] with ξ hξ
  exact hξ.trans (planeHat hU p ξ)

theorem planeVectorNorm (hU : IsFiniteVolOpen U) (p : Euc d) :
    ‖planeVector hU p‖ ^ 2 = vol U := by
  rw [← squareEq, ← massP hU, ← integral_sub_right_eq_self (fun ξ => ‖P U ξ‖ ^ 2) p]
  apply integral_congr_ae
  filter_upwards [planeVectorAE hU p] with ξ hξ
  rw [hξ]

def point (hU : IsFiniteVolOpen U) (p : Euc d) : H d →L[ℝ] ℂ :=
  ((innerSL ℂ (planeVector hU p)).restrictScalars ℝ).comp (lowL d)

def profile (hU : IsFiniteVolOpen U) (m : H d) (p : Euc d) := point hU p m

theorem profileBound (hU : IsFiniteVolOpen U) (m : H d) (p : Euc d) :
    ‖profile hU m p‖ ^ 2 ≤ vol U * ‖low m‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (planeVector hU p) (low m)) 2
  rw [mul_pow, planeVectorNorm hU] at h
  exact h

theorem profileCore (hU : IsFiniteVolOpen U) (v : testFunctions U) :
    profile hU (liftCore U v) = testHat v := by
  have h1 := toC_integrable v.property
  have h2 := toC_memLp v.property
  have hl : low (liftCore U v) = 𝓕 (h2.toLp _) := by
    apply Lp.ext
    exact (lowOf (liftEncodes v)).trans (toLp_fourier_ae_core h1 h2).symm
  funext p
  change inner ℂ (𝓕 ((planeMem hU p).toLp _)) (low (liftCore U v)) = 𝓕 (toC v) p
  rw [hl, Lp.inner_fourier_eq, L2.inner_def, hatApply]
  apply integral_congr_ae
  filter_upwards [(planeMem hU p).coeFn_toLp, h2.coeFn_toLp] with x hpx hx
  rw [hpx, hx, RCLike.inner_apply']
  by_cases hu : x ∈ U
  · simp [planeU, indicatorU, hu, Circle.smul_def, Real.fourierChar_apply,
      ← Complex.exp_conj, map_ofNat, mul_comm]
  · have hv : v.val x = 0 := by
      by_contra hne
      exact hu (v.property.2.2 (subset_tsupport _ (Function.mem_support.mpr hne)))
    simp [toC, hv]

theorem profileAE (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) :
    (low m : Euc d → ℂ) =ᵐ[volume] profile hU m := by
  obtain ⟨v,hv⟩ := formSeq hm
  obtain ⟨a,ha,h⟩ := (tendstoInMeasure_of_tendsto_Lp ((lowCont.tendsto _).comp hv)).exists_seq_tendsto_ae
  have hl (n : ℕ) := lowOf (liftEncodes (v (a n)))
  filter_upwards [h, ae_all_iff.mpr hl] with ξ hξ hξ'
  have ht := ((point hU ξ).continuous.tendsto m).comp (hv.comp ha.tendsto_atTop)
  refine tendsto_nhds_unique hξ (ht.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  change profile hU (liftCore U (v (a n))) ξ = low (liftCore U (v (a n))) ξ
  rw [profileCore, hξ' n]

theorem profileMeas (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) :
    Measurable (profile hU m) := by
  obtain ⟨v,hv⟩ := formSeq hm
  apply measurable_of_tendsto_metrizable
    (f := fun n => profile hU (liftCore U (v n)))
  · intro n
    rw [profileCore]
    exact (hatCont (toC_integrable (v n).property)).measurable
  · rw [tendsto_pi_nhds]
    intro p
    exact ((point hU p).continuous.tendsto m).comp hv

theorem realHat (v : Euc d → ℝ) (p : Euc d) : testHat v (-p) = conj (testHat v p) := by
  unfold testHat
  rw [hatApply, hatApply, ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp [Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

theorem profileReal (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) (p : Euc d) :
    profile hU m (-p) = conj (profile hU m p) := by
  obtain ⟨v,hv⟩ := formSeq hm
  have h (q : Euc d) : Tendsto (fun n => testHat (v n).val q) atTop (𝓝 (profile hU m q)) := by
    simp_rw [← profileCore hU]
    exact ((point hU q).continuous.tendsto m).comp hv
  have ht := (Complex.continuous_conj.tendsto _).comp (h p)
  apply tendsto_nhds_unique (h (-p))
  simp_rw [realHat]
  exact ht

theorem profilePair (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) (p : Euc d) :
    (∫ ξ, conj (P U ξ) * profile hU m (p+ξ)) = profile hU m p := by
  change _ = inner ℂ (planeVector hU p) (low m)
  rw [L2.inner_def, ← integral_add_left_eq_self
    (fun ξ => inner ℂ (planeVector hU p ξ) (low m ξ)) p]
  apply integral_congr_ae
  have hp := (measurePreserving_add_left (volume : Measure (Euc d)) p).quasiMeasurePreserving
  filter_upwards [hp.ae (planeVectorAE hU p), hp.ae (profileAE hU hm)] with ξ hξ he
  rw [hξ, he, add_sub_cancel_left, RCLike.inner_apply']

theorem profileEncodes (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) :
    encodes m (profile hU m) := by
  filter_upwards [lowEq m, profileAE hU hm] with ξ he hξ
  rw [← hξ, he, smul_inv_smul₀ (Wpos ξ).ne']

theorem profileMass (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) :
    (∫ ξ, ‖profile hU m ξ‖ ^ 2) = ‖low m‖ ^ 2 := by
  rw [← squareEq]
  apply integral_congr_ae
  filter_upwards [profileAE hU hm] with ξ he
  rw [he]

theorem profileEnergy (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) :
    Integrable (fun ξ => kinetic ξ * ‖profile hU m ξ‖ ^ 2) ∧
    (∫ ξ, kinetic ξ * ‖profile hU m ξ‖ ^ 2) = ‖m‖ ^ 2 - ‖low m‖ ^ 2 := by
  have he : (fun ξ => kinetic ξ * ‖profile hU m ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ => ‖m ξ‖ ^ 2 - ‖low m ξ‖ ^ 2) := by
    filter_upwards [profileEncodes hU hm, profileAE hU hm] with ξ hξ hξ'
    rw [hξ, hξ', Wnorm]
    ring
  refine ⟨((squareInt m).sub (squareInt (low m))).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub (squareInt _) (squareInt _), squareEq, squareEq]

end Projection

end Drum
end
