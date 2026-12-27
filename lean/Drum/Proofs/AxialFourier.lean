-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

/- The L¹/L² compatibility proof below is adapted from Drum.Proofs.Spectrum,
where the auxiliary Fourier representatives are private. -/
section General
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
private def axIP (f g : Z → ℂ) : ℂ := ∫ x : Z, starRingEnd ℂ (f x) * g x
theorem lp_fourier_ae {f : Z → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Z))) : Z → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Z)) Real.continuous_fourierChar
      continuous_inner h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hcont.locallyIntegrable ?_
  intro g hg hgs
  let G : SchwartzMap (Z) ℂ :=
    (hgs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = ((g x : ℝ) : ℂ) := fun _ => rfl
  have k := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h2.toLp f)) G
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at k
  have hflip : ∫ ξ, 𝓕 (G : Z → ℂ) ξ • f ξ = ∫ x, G x • 𝓕 f x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Z))
      (μ := (volume : Measure (Z))) (ν := (volume : Measure (Z)))
      Real.continuous_fourierChar continuous_inner G.integrable h1
    rw [flip_innerₗ] at h; exact h
  have e1 : ∫ x, g x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Z))) x =
      ∫ x, G x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Z))) x := by
    simp only [hG, Complex.real_smul, smul_eq_mul]
  have e2 : ∫ x, (𝓕 G : SchwartzMap (Z) ℂ) x • (h2.toLp f : Lp ℂ 2 (volume : Measure (Z))) x =
      ∫ x, 𝓕 (G : Z → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e3 : ∫ x, G x • 𝓕 f x = ∫ x, g x • 𝓕 f x := by
    simp only [hG, Complex.real_smul, smul_eq_mul]
  exact e1.trans (k.symm.trans (e2.trans (hflip.trans e3)))

theorem plancherel {f : Z → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hae := lp_fourier_ae h1 h2
  have hmem : MemLp (𝓕 f) 2 := MemLp.ae_eq hae (Lp.memLp _)
  have hip : ∀ {a b : Z → ℂ} (A B : Lp ℂ 2 (volume : Measure (Z))),
      (A : Z → ℂ) =ᵐ[volume] a → (B : Z → ℂ) =ᵐ[volume] b → inner ℂ A B = axIP a b := by
    intro a b A B hA hB
    refine (L2.inner_def (𝕜 := ℂ) A B).trans ?_
    unfold axIP
    refine integral_congr_ae ?_
    filter_upwards [hA, hB] with x hx hy
    rw [hx, hy]; exact RCLike.inner_apply' _ _
  have hself : ∀ h : Z → ℂ, axIP h h = ((∫ x, ‖h x‖ ^ 2 : ℝ) : ℂ) := fun h => by
    rw [← integral_complex_ofReal]; unfold axIP
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  have heqC : ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    calc ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)
        = axIP (𝓕 f) (𝓕 f) := (hself _).symm
      _ = inner ℂ (𝓕 (h2.toLp f)) (𝓕 (h2.toLp f)) := (hip _ _ hae hae).symm
      _ = inner ℂ (h2.toLp f) (h2.toLp f) := Lp.inner_fourier_eq _ _
      _ = axIP f f := hip _ _ h2.coeFn_toLp h2.coeFn_toLp
      _ = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := hself f
  exact ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem,
    Complex.ofReal_injective heqC⟩


end General
theorem cePlancherel (ho : MeasurableSet U) (hf : volume U < ⊤) :
    Integrable (fun ξ => ‖ceP U ξ‖ ^ 2) ∧ (∫ ξ, ‖ceP U ξ‖ ^ 2) = vol U := by
  have hi : Integrable (U.indicator (fun _ => (1:ℂ))) :=
    (integrableOn_const hf.ne).integrable_indicator ho
  have h2 : MemLp (U.indicator (fun _ => (1:ℂ))) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
    have he : (fun x => ‖U.indicator (fun _ => (1:ℂ)) x‖ ^ 2) = U.indicator (fun _ => (1:ℝ)) := by
      funext x; by_cases hx : x ∈ U <;> simp [hx]
    rw [he]
    exact (integrableOn_const hf.ne).integrable_indicator ho
  obtain ⟨hp,hq⟩ := plancherel hi h2
  refine ⟨hp,hq.trans ?_⟩
  have he : (fun x => ‖U.indicator (fun _ => (1:ℂ)) x‖ ^ 2) = U.indicator (fun _ => (1:ℝ)) := by
    funext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [he,integral_indicator ho,setIntegral_const]
  simp [vol,Measure.real]

theorem ceP_scale (U : Set (Euc d)) (hr : 0 < r) (ξ : Euc d) :
    ceP (dilateSet r U) ξ = (r ^ d : ℝ) • ceP U (r • ξ) := by
  let f := fun x : Euc d =>
    Real.fourierChar (-⟪x,ξ⟫) • (dilateSet r U).indicator (fun _ => (1:ℂ)) x
  have h := Measure.integral_comp_smul volume f r
  rw [finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos hr _))] at h
  have he : (∫ x, f (r • x)) = ceP U (r • ξ) := by
    rw [ceP,Real.fourier_eq]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    have hx : r • x ∈ dilateSet r U ↔ x ∈ U := by simp [dilateSet,inv_smul_smul₀ hr.ne']
    by_cases hu : x ∈ U <;> simp [f,Set.indicator,hx,hu,real_inner_smul_left,real_inner_smul_right]
  rw [← he,h,smul_inv_smul₀ (pow_pos hr _).ne',ceP,Real.fourier_eq]

theorem ceR_scale (hr : 0 < r) (e ξ : Euc d) : ceR e (r • ξ) = r * ceR e ξ := by
  rw [ceR,ceR,norm_smul,Real.norm_eq_abs,abs_of_pos hr,real_inner_smul_left,
    mul_pow,mul_pow,← mul_sub,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
  ring

def weighted (U : Set (Euc d)) (e : Euc d) (E : ℝ) :=
  ∫ ξ, ceWeight d (ceR e ξ / √E) * ‖ceP U ξ‖ ^ 2

theorem weighted_scale (U : Set (Euc d)) (e : Euc d) (hr : 0 < r) :
    weighted (dilateSet r U) e 1 = r^d * weighted U e (r^2) := by
  let g := fun ξ => ceWeight d (ceR e ξ / √(r^2)) * ‖ceP U ξ‖ ^ 2
  have h := Measure.integral_comp_smul volume g r
  rw [finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos hr _)),smul_eq_mul] at h
  calc
    _ = (r^d)^2 * ∫ ξ : Euc d, g (r • ξ) := by
      rw [weighted, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only [g]
      rw [ceP_scale U hr, ceR_scale hr, Real.sqrt_one, Real.sqrt_sq hr.le, div_one,
        mul_div_cancel_left₀ _ hr.ne', norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
      ring
    _ = _ := by rw [h]; change _ = r^d * ∫ ξ, g ξ; field_simp

end Axial
end Drum
end
