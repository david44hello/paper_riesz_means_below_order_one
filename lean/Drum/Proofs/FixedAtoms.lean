-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedForms
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Compactified spectrum

An eigenvalue e is represented by y = 1/(1+e). The unused weight of a
finite-dimensional approximation sits at y = 0, where every resolvent
vanishes. Thus the approximating objects are probability measures on
a fixed compact interval. -/

abbrev SpecI := Set.Icc (0 : ℝ) 1
abbrev SpectralProb := ProbabilityMeasure SpecI

def point (e : ℝ) (he : 0 ≤ e) : SpecI :=
  ⟨(1 + e)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

def infinityPoint : SpecI := ⟨0, le_rfl, zero_le_one⟩

def kernel (s : ℝ) (y : SpecI) : ℝ := y.val / (y.val + s * (1 - y.val))

theorem kernel_denom_pos {s : ℝ} (hs : 0 < s) (y : SpecI) :
    0 < y.val + s * (1 - y.val) := by
  rcases y.property.1.eq_or_lt with h | h
  · rw [← h]
    simpa using hs
  exact add_pos_of_pos_of_nonneg h (mul_nonneg hs.le (sub_nonneg.mpr y.property.2))

theorem kernel_continuous {s : ℝ} (hs : 0 < s) : Continuous (kernel s) :=
  continuous_subtypeVal.div (by fun_prop) fun y => (kernel_denom_pos hs y).ne'

theorem kernel_point {s e : ℝ} (hs : 0 < s) (he : 0 ≤ e) :
    kernel s (point e he) = (1 + s * e)⁻¹ := by
  apply (div_eq_iff (kernel_denom_pos hs (point e he)).ne').mpr
  dsimp only [point]
  field_simp
  ring

theorem kernel_infinity (s : ℝ) : kernel s infinityPoint = 0 := zero_div _

def response (M s : ℝ) (μ : SpectralProb) : ℝ := M * ∫ y, kernel s y ∂(μ : Measure SpecI)

theorem continuous_response (M : ℝ) {s : ℝ} (hs : 0 < s) : Continuous (response M s) := by
  let f := BoundedContinuousFunction.mkOfCompact
    (⟨kernel s, kernel_continuous hs⟩ : ContinuousMap SpecI ℝ)
  exact continuous_const.mul (ProbabilityMeasure.continuous_integral f)

theorem atomic_response {M : ℝ} (hM : 0 < M) {n : ℕ} {w e : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i) (hsum : ∑ i, w i ≤ M) :
    ∃ μ : SpectralProb, ∀ s : ℝ, 0 < s → response M s μ = ∑ i, w i / (1 + s * e i) := by
  let δ (j : Fin n) : Measure SpecI := ENNReal.ofReal (w j) • Measure.dirac (point (e j) (he j))
  let η : Measure SpecI := ENNReal.ofReal (M - ∑ i, w i) • Measure.dirac infinityPoint
  let ν := η + ∑ j, δ j
  have hν : ν univ = ENNReal.ofReal M := by
    have hd (j) : δ j univ = ENNReal.ofReal (w j) := by
      simp [δ, smul_apply]
    have hη : η univ = ENNReal.ofReal (M - ∑ i, w i) := by simp [η, smul_apply]
    unfold ν
    rw [add_apply, sum_apply, hη]
    simp_rw [hd]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
      ← ENNReal.ofReal_add (sub_nonneg.mpr hsum) (Finset.sum_nonneg (fun i _ => hw i)),
      sub_add_cancel]
  have hm : IsProbabilityMeasure ((ENNReal.ofReal M)⁻¹ • ν) := by
    constructor
    rw [smul_apply, hν, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top]
  refine ⟨⟨_, hm⟩, ?_⟩
  intro s hs
  have hi (j : Fin n) : Integrable (kernel s) (δ j) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have hj : Integrable (kernel s) η :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  change M * (∫ y, kernel s y ∂(ENNReal.ofReal M)⁻¹ • ν) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le, smul_eq_mul,
    mul_inv_cancel_left₀ hM.ne', integral_add_measure hj
      (integrable_finsetSum_measure.mpr (fun j _ => hi j)),
    integral_finsetSum_measure (fun j _ => hi j)]
  have hη : (∫ y, kernel s y ∂η) = 0 := by
    unfold η
    rw [integral_smul_measure, integral_dirac, kernel_infinity, smul_zero]
  rw [hη, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold δ
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_dirac,
    kernel_point hs, div_eq_mul_inv]

/-- One compactified measure works simultaneously at all positive times
on each finite-dimensional subspace of the form core. -/
theorem finite_response (hU : IsFiniteVolOpen U) (V : Submodule ℝ (Euc d → ℝ))
    [FiniteDimensional ℝ V] (hV : V ≤ testFunctions U) :
    ∃ μ : SpectralProb, ∀ s : ℝ, 0 < s →
      IsGreatest (Set.range fun v : V => vol U - cost U s v.val) (response (vol U) s μ) := by
  obtain ⟨n, w, e, hw, he, hopt⟩ := finite_core_gain hU hV
  have hsum : ∑ i, w i ≤ vol U := by
    obtain ⟨v, hv⟩ := (hopt 0 le_rfl).1
    simp only [zero_mul, add_zero, div_one] at hv
    exact hv ▸ sub_le_self _ (cost_nonneg U le_rfl v.val)
  obtain ⟨μ, hm⟩ := atomic_response hU.vol_pos hw he hsum
  exact ⟨μ, fun s hs => (hm s hs).symm ▸ hopt s hs.le⟩

theorem core_response (hU : IsFiniteVolOpen U) (a : Finset (testFunctions U)) :
    ∃ μ : SpectralProb, ∀ s : ℝ, 0 < s →
      response (vol U) s μ ≤ vol U - loss U s ∧
      ∀ v ∈ a, vol U - cost U s v.val ≤ response (vol U) s μ := by
  let S := Subtype.val '' (a : Set (testFunctions U))
  let V := Submodule.span ℝ S
  have hf : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (a.finite_toSet.image _)
  have hV : V ≤ testFunctions U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  obtain ⟨μ, hm⟩ := finite_response hU V hV
  refine ⟨μ, fun s hs => ?_⟩
  obtain ⟨⟨v, he⟩, hb⟩ := hm s hs
  constructor
  · rw [← he]
    exact sub_le_sub_left (loss_le_cost hs.le (hV v.property)) _
  · intro w hw
    have hw' : w.val ∈ V := Submodule.subset_span (Set.mem_image_of_mem _ hw)
    exact hb ⟨⟨_, hw'⟩, rfl⟩

/-- A cluster point of the Galerkin measures recovers the infimum over
the entire smooth core at every positive time. No separability argument
or interchange of infima in time is needed. -/
theorem compact_response (hU : IsFiniteVolOpen U) :
    ∃ μ : SpectralProb, ∀ s : ℝ, 0 < s → response (vol U) s μ = vol U - loss U s := by
  choose ν hν using core_response hU
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map ν atTop) (by simp)
  refine ⟨μ, fun s hs => ?_⟩
  let l := 𝓝 μ ⊓ Filter.map ν atTop
  have hl : l.NeBot := hμ
  have ht : Tendsto (response (vol U) s) l (𝓝 (response (vol U) s μ)) :=
    ((continuous_response (vol U) hs).tendsto μ).mono_left inf_le_left
  apply le_antisymm
  · apply le_of_tendsto ht
    apply Eventually.filter_mono (show l ≤ Filter.map ν atTop from inf_le_right)
    rw [eventually_map]
    exact Eventually.of_forall fun a => (hν a s hs).1
  · rw [sub_le_comm]
    refine le_loss fun v hv => ?_
    rw [sub_le_comm]
    apply ge_of_tendsto ht
    apply Eventually.filter_mono (show l ≤ Filter.map ν atTop from inf_le_right)
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop ({⟨v, hv⟩} : Finset (testFunctions U))] with a ha
    exact (hν a s hs).2 ⟨v, hv⟩ (ha (Finset.mem_singleton_self _))

end Fixed
end Drum
end
