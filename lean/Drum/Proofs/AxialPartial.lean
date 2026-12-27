-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialGeometry

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

def areaWave (R : Direction d) (U : Set (Euc d)) (t : ℝ) (z : Plane d) :=
  ceP (sectionAt R U t) z

def ind (U : Set (Euc d)) := U.indicator (fun _ => (1:ℂ))

theorem ind_int (ho : IsOpen U) (hb : Bornology.IsBounded U) : Integrable (ind U) :=
  (integrableOn_const hb.measure_lt_top.ne).integrable_indicator ho.measurableSet

theorem ind_meas (ho : IsOpen U) : StronglyMeasurable (ind U) :=
  stronglyMeasurable_const.indicator ho.measurableSet

theorem partial_eq (R : Direction d) (U : Set (Euc d)) (t : ℝ) (z : Plane d) :
    areaWave R U t z =
    ∫ p, Real.fourierChar (-⟪p,z⟫) • ind U (coords R (t,p)) := by
  rw [areaWave,ceP,Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hx : coords R (t,p) ∈ U <;> simp [ind,sectionAt,hx]

theorem partial_meas (R : Direction d) (ho : IsOpen U) :
    StronglyMeasurable (Function.uncurry (areaWave R U)) := by
  have hm : StronglyMeasurable (Function.uncurry
      (fun w : ℝ × Plane d => fun p : Plane d =>
        Real.fourierChar (-⟪p,w.2⟫) • ind U (coords R (w.1,p)))) := by
    have hc : Continuous (fun x : (ℝ × Plane d) × Plane d => Real.fourierChar (-⟪x.2,x.1.2⟫)) := by
      exact Real.continuous_fourierChar.comp (by fun_prop)
    exact hc.stronglyMeasurable.smul ((ind_meas ho).comp_measurable
      (show Measurable (fun x : (ℝ × Plane d) × Plane d => coords R (x.1.1,x.2)) by fun_prop))
  change StronglyMeasurable (fun w : ℝ × Plane d => areaWave R U w.1 w.2)
  simp_rw [partial_eq]
  exact hm.integral_prod_right

theorem partial_int (R : Direction d) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (z : Plane d) : Integrable (fun t => areaWave R U t z) := by
  let f (x : ℝ × Plane d) := Real.fourierChar (-⟪x.2,z⟫) • ind U (coords R x)
  have hi := ((coords_mp R).integrable_comp (ind_int ho hb).aestronglyMeasurable).mpr
    (ind_int ho hb)
  have hc : Continuous (fun x : ℝ × Plane d => Real.fourierChar (-⟪x.2,z⟫)) :=
    Real.continuous_fourierChar.comp (by fun_prop)
  have hm : Integrable f (volume.prod volume) := by
    refine hi.mono (hc.stronglyMeasurable.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simp [f,Circle.smul_def]
  simp_rw [partial_eq]
  exact hm.integral_prod_left

theorem partial_two (R : Direction d) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (z : Plane d) : MemLp (fun t => areaWave R U t z) 2 := by
  obtain ⟨a,ha⟩ := hb.subset_ball (0:Euc d)
  let B := Metric.ball (0 : Plane d) a
  have hB : Integrable (ind B) := ind_int Metric.isOpen_ball Metric.isBounded_ball
  have hle (t : ℝ) : ‖areaWave R U t z‖ ≤ ∫ p, ‖ind B p‖ := by
    rw [partial_eq]
    refine norm_integral_le_of_norm_le hB.norm (ae_of_all _ fun p => ?_)
    by_cases h : coords R (t,p) ∈ U
    · have h' : p ∈ B := by
        have hp := ha h
        simp only [B,Metric.mem_ball,dist_zero_right] at hp ⊢
        exact (section_le R t p).trans_lt hp
      simp [ind,h,h',Circle.smul_def]
    · simp [ind,h]
  have hi := partial_int R ho hb z
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.mul_const (∫ p, ‖ind B p‖)).mono'
    (hi.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_left (hle t) (norm_nonneg _)

theorem split_wave (R : Direction d) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (z : Plane d) (s : ℝ) :
    ceP U (coords R (s,z)) = 𝓕 (fun t => areaWave R U t z) s := by
  let g := fun p => Real.fourierChar (-⟪p,coords R (s,z)⟫) • ind U p
  have hc : Continuous (fun p => Real.fourierChar (-⟪p,coords R (s,z)⟫)) :=
    Real.continuous_fourierChar.comp (by fun_prop)
  have hg : Integrable g := by
    refine (ind_int ho hb).mono
      (hc.stronglyMeasurable.smul (ind_meas ho)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by simp [g,Circle.smul_def]
  have hp := ((coords_mp R).integrable_comp hg.aestronglyMeasurable).mpr hg
  rw [ceP,Real.fourier_eq,Real.fourier_eq]
  change (∫ p, g p) = _
  rw [← (coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding g]
  change (∫ p, (g ∘ coords R) p ∂volume.prod volume) = _
  rw [integral_prod _ hp]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [partial_eq,Circle.smul_def,smul_eq_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply,g,coords_inner,Real.inner_apply,neg_add,AddChar.map_add_eq_mul,
    Circle.smul_def,Circle.coe_mul,smul_eq_mul]
  rw [mul_comm t s]
  ring

theorem partial_plancherel (R : Direction d) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (z : Plane d) :
    (∫ s, ‖ceP U (coords R (s,z))‖^2) = ∫ t, ‖areaWave R U t z‖^2 := by
  simp_rw [split_wave R ho hb]
  exact (plancherel (partial_int R ho hb z) (partial_two R ho hb z)).2

theorem slice_volume (R : Direction d) (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    Integrable (fun t => vol (sectionAt R U t)) ∧ (∫ t, vol (sectionAt R U t)) = vol U := by
  let f := U.indicator (fun _ => (1:ℝ))
  have hi : Integrable f := (integrableOn_const hb.measure_lt_top.ne).integrable_indicator
    ho.measurableSet
  have hp := ((coords_mp R).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (fun t => vol (sectionAt R U t)) = (fun t => ∫ z, (f ∘ coords R) (t,z)) := by
    funext t
    have h : (fun z => (f ∘ coords R) (t,z)) = (sectionAt R U t).indicator (fun _ => (1:ℝ)) := by
      funext z; by_cases h : coords R (t,z) ∈ U <;> simp [f,h,sectionAt]
    rw [h, integral_indicator (open_section R ho t).measurableSet,setIntegral_const]
    simp [Measure.real,vol]
  rw [he]
  refine ⟨hp.integral_prod_left,?_⟩
  rw [← integral_prod _ hp]
  change (∫ x, f (coords R x) ∂volume.prod volume) = _
  rw [(coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding,show
    (∫ x, f x) = ∫ x in U, (1:ℝ) from integral_indicator ho.measurableSet,setIntegral_const]
  simp [Measure.real,vol]

theorem power_int (R : Direction d) (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    Integrable (fun p : ℝ × Plane d => ‖areaWave R U p.1 p.2‖^2) (volume.prod volume) := by
  have hk (t : ℝ) := cePlancherel (open_section R ho t).measurableSet
    (bounded_section R hb t).measure_lt_top
  rw [integrable_prod_iff (by
    exact ((partial_meas R ho).norm.pow 2).aestronglyMeasurable)]
  refine ⟨ae_of_all _ fun t => (hk t).1, (slice_volume R ho hb).1.congr (ae_of_all _ fun t => ?_)⟩
  simp only [areaWave,Real.norm_of_nonneg (sq_nonneg _)]
  exact (hk t).2.symm

def transverse (R : Direction d) (U : Set (Euc d)) (t : ℝ) :=
  ∫ z, ceWeight d (2 * π * ‖z‖) * ‖areaWave R U t z‖^2

theorem transverse_integral (hd : 2 ≤ d) (R : Direction d) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) :
    Integrable (transverse R U) ∧
    (∫ t, transverse R U t) = weighted U (coords R (1,0)) 1 := by
  let g (p : ℝ × Plane d) := ceWeight d (2*π*‖p.2‖) * ‖areaWave R U p.1 p.2‖^2
  have hg : Integrable g (volume.prod volume) := by
    have hp := power_int R ho hb
    have hc : Continuous (fun p : ℝ × Plane d => ceWeight d (2*π*‖p.2‖)) :=
      (weight_cont hd).comp (by fun_prop)
    refine (hp.const_mul (wmax d)).mono'
      (hc.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    refine ae_of_all _ fun p => ?_
    obtain ⟨hl,hu⟩ := weight_bound hd (2*π*‖p.2‖)
    unfold g
    rw [Real.norm_of_nonneg (mul_nonneg hl (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  let f (x : Euc d) := ceWeight d (ceR (coords R (1,0)) x / √1) * ‖ceP U x‖^2
  have hf : Integrable f := weighted_int hd ho hb.measure_lt_top _ 1
  have hp := ((coords_mp R).integrable_comp hf.aestronglyMeasurable).mpr hf
  refine ⟨hg.integral_prod_left, ?_⟩
  change (∫ t, ∫ z, g (t,z)) = ∫ ξ, f ξ
  rw [← integral_prod _ hg,integral_prod_symm _ hg,
    ← (coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding f,
    integral_prod_symm (fun x => f (coords R x)) hp]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, f,g,coords_ceR,Real.sqrt_one,div_one]
  rw [integral_const_mul,integral_const_mul,partial_plancherel R ho hb]

end Axial
end Drum
end
