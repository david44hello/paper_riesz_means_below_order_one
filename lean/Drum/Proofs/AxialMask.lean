-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialReal
public import Drum.Proofs.AxialPartial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

open scoped ComplexConjugate

def restrict (U : Set (Euc d)) (h : MeasurableSet U) (u : RealSpace d) : RealSpace d := by
  let f := (u : CSpace d)
  let g := U.indicator (f : Euc d → ℂ)
  have hi := (Lp.memLp f).indicator h.nullMeasurableSet
  refine ⟨hi.toLp g, ?_⟩
  change ∀ᵐ x ∂volume, conj (hi.toLp g x) = _
  filter_upwards [hi.coeFn_toLp,real_ae u] with x hx hx'
  rw [hx]
  by_cases he : x ∈ U <;> simp [he,f,hx']

theorem restrict_eq (h : MeasurableSet U) (u : RealSpace d) :
    ((restrict U h u : CSpace d) : Euc d → ℂ) =ᵐ[volume]
      U.indicator ((u : CSpace d) : Euc d → ℂ) :=
  ((Lp.memLp (u : CSpace d)).indicator h.nullMeasurableSet).coeFn_toLp

def indicatorMap (U : Set (Euc d)) (h : MeasurableSet U) :
    RealSpace d →ₗ[ℝ] RealSpace d where
  toFun := restrict U h
  map_add' u v := by
    apply Subtype.ext
    change (restrict U h (u+v) : CSpace d) = (restrict U h u : CSpace d) + (restrict U h v : CSpace d)
    apply Lp.ext
    filter_upwards [restrict_eq h (u+v),restrict_eq h u,restrict_eq h v,
      Lp.coeFn_add (restrict U h u : CSpace d) (restrict U h v : CSpace d),
      Lp.coeFn_add (u : CSpace d) (v : CSpace d)] with x hx hu hv hab hc
    rw [hx,hab,Pi.add_apply,hu,hv]
    by_cases he : x ∈ U
    · rw [indicator_of_mem he,indicator_of_mem he,indicator_of_mem he]; exact hc
    · simp [he]
  map_smul' c u := by
    apply Subtype.ext
    change (restrict U h (c • u) : CSpace d) = c • (restrict U h u : CSpace d)
    apply Lp.ext
    filter_upwards [restrict_eq h (c • u),restrict_eq h u,
      Lp.coeFn_smul c (restrict U h u : CSpace d),Lp.coeFn_smul c (u : CSpace d)]
        with x hx hu hab hc
    rw [hx,hab,Pi.smul_apply,hu]
    by_cases he : x ∈ U
    · rw [indicator_of_mem he,indicator_of_mem he]; exact hc
    · simp [he]

def sectionMask (U : Set (Euc d)) (h : MeasurableSet U) : Exterior (RealSpace d) where
  M := indicatorMap U h
  idem u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [restrict_eq h (restrict U h u),restrict_eq h u] with x hh hu
    change (restrict U h (restrict U h u) : CSpace d) x = (restrict U h u : CSpace d) x
    rw [hh]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hu,indicator_of_notMem hx]
  symm u v := by
    apply Complex.ofReal_injective
    rw [← real_inner,← real_inner,L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [restrict_eq h u,restrict_eq h v] with x hu hv
    change inner ℂ ((restrict U h u : CSpace d) x) ((v : CSpace d) x) =
      inner ℂ ((u : CSpace d) x) ((restrict U h v : CSpace d) x)
    rw [hu,hv]
    by_cases hx : x ∈ U <;> simp [hx]

theorem mask_on_test (ho : IsOpen U) {v : Euc d → ℝ}
    (hv : v ∈ testFunctions U) (h : v ∈ testFunctions (Set.univ : Set (Euc d))) :
    (sectionMask U ho.measurableSet).M (inj v h) = inj v h := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [restrict_eq ho.measurableSet (inj v h),inj_coe h] with x he hx
  change (restrict U ho.measurableSet (inj v h) : CSpace d) x = _
  rw [he]
  by_cases hh : x ∈ U
  · rw [indicator_of_mem hh]
  · have hz : v x = 0 := by
      by_contra hn
      exact hh (hv.2.2 (subset_tsupport v (Function.mem_support.mpr hn)))
    rw [indicator_of_notMem hh]
    exact (hx.trans (by simp [hz])).symm

def wave (U : Set (Euc d)) (q x : Euc d) := (Real.fourierChar ⟪x,q⟫) • ind U x

theorem wave_norm (U : Set (Euc d)) (q x : Euc d) : ‖wave U q x‖ = ‖ind U x‖ := by
  simp [wave,Circle.smul_def]

theorem wave_data (ho : IsOpen U) (hb : Bornology.IsBounded U) (q : Euc d) :
    Integrable (wave U q) ∧ MemLp (wave U q) 2 := by
  have hc : Continuous (fun x : Euc d => Real.fourierChar ⟪x,q⟫) :=
    Real.continuous_fourierChar.comp (by fun_prop)
  have hm : AEStronglyMeasurable (wave U q) volume :=
    (hc.stronglyMeasurable.smul (ind_meas ho)).aestronglyMeasurable
  refine ⟨(ind_int ho hb).mono hm (ae_of_all _ fun x => (wave_norm U q x).le),
    (memLp_two_iff_integrable_sq_norm hm).mpr ?_⟩
  refine (ind_int ho hb).norm.mono' (hm.norm.pow 2) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ U <;> simp [wave_norm,ind,hx]

theorem wave_ft (U : Set (Euc d)) (q p : Euc d) :
    conj (𝓕 (wave U q) p) = ceP U (q-p) := by
  rw [ceP,Real.fourier_eq,Real.fourier_eq,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ U
  · simp [wave,Circle.smul_def,ind,hx,Real.fourierChar_apply,inner_sub_right,← Complex.exp_conj,
      map_ofNat, ← Complex.exp_add]
    congr 1
    ring
  · simp [wave,ind,hx]

theorem restrict_int (ho : IsOpen U) (hb : Bornology.IsBounded U) (u : RealSpace d) :
    Integrable (U.indicator ((u : CSpace d) : Euc d → ℂ)) := by
  have hi := (wave_data ho hb 0).2.integrable_mul (Lp.memLp (u : CSpace d))
  refine hi.congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ U <;> simp [wave,ind,hx]

theorem wave_pair (U : Set (Euc d)) (u : RealSpace d) (q x : Euc d) :
    inner ℂ (wave U q x) ((u : CSpace d) x) =
      Real.fourierChar (-⟪x,q⟫) • U.indicator ((u : CSpace d) : Euc d → ℂ) x := by
  rw [RCLike.inner_apply']
  by_cases hx : x ∈ U <;> simp [wave,ind,hx,Circle.smul_def,Real.fourierChar_apply,
    ← Complex.exp_conj,map_ofNat]

theorem wave_product (ho : IsOpen U) (hb : Bornology.IsBounded U) (u : RealSpace d)
    (q : Euc d) :
    Integrable (fun p => ceP U (q-p)*hat d u p) ∧
      𝓕 (U.indicator ((u : CSpace d) : Euc d → ℂ)) q = ∫ p, ceP U (q-p) * hat d u p := by
  obtain ⟨hi,hm⟩ := wave_data ho hb q
  let w : CSpace d := hm.toLp _
  have he : (fun p => inner ℂ ((𝓕 w : CSpace d) p) (hat d u p)) =ᵐ[volume]
      fun p => ceP U (q-p)*hat d u p := by
    filter_upwards [lp_fourier_ae hi hm] with p hp
    change inner ℂ ((𝓕 (hm.toLp (wave U q)) : CSpace d) p) _ = _
    rw [RCLike.inner_apply',hp,wave_ft]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (𝓕 w : CSpace d) (hat d u)).congr he,?_⟩
  rw [Real.fourier_eq,← integral_congr_ae he,← L2.inner_def]
  change _ = inner ℂ (𝓕 w) (𝓕 (u : CSpace d))
  rw [Lp.inner_fourier_eq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  change _ = inner ℂ (hm.toLp (wave U q) x) ((u : CSpace d) x)
  rw [hx,wave_pair]

theorem mask_fourier (ho : IsOpen U) (hb : Bornology.IsBounded U) (u : RealSpace d) :
    ∀ᵐ q ∂volume, hat d ((sectionMask U ho.measurableSet).M u) q =
      ∫ p, ceP U (q-p) * hat d u p := by
  have he := fourier_raw (restrict_int ho hb u) (restrict_eq ho.measurableSet u)
  exact he.trans (ae_of_all _ fun q => (wave_product ho hb u q).2)

end Axial
end Drum
end
