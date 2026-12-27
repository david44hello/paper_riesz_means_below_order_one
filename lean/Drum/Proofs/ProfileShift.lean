-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileTails

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Passage from the weighted level tests to the exceptional volume
of wrong predictions at a fixed displacement. -/

variable {U : ℕ → Set (Euc d)} {V : ℕ → Euc d → ℝ}

theorem fail_pattern (hd : 1 ≤ d) (hp : Projections d) (hU : ∀ i, IsFiniteVolOpen (U i))
    (b : Bool) (r : Euc d) {ε : ℝ} (he : 0 < ε) :
    Pattern U b (fun i => ind (fails hd (U i) b i r ε)) (fun _ _ => 0) := by
  refine ⟨fun i => ⟨measurable_const.indicator (fail_meas hd hp (hU i) b i r ε),
    ind_mem _⟩,fun _ _ => ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,?_⟩
  intro k hk y n e hn ht hf z hz l hl
  let w := (1-l) • disp b z
  have hV : ∀ i, IsFiniteVolOpen (U (k i)) := fun i => hU _
  have h1 := tangent_offset b hp hV hk hn ht hf hz hl
  have h2 := tangent_direction hd hp hV hn ht hf w
  have h3 : Tendsto (fun i => ⟪r, direction hd (U (k i)) (y i+w)⟫) atTop (𝓝 ⟪r,e⟫) :=
    tendsto_const_nhds.inner h2
  have h4 := (cdf_cont.tendsto _).comp (h1.add h3)
  have h5 := tangent_limit hp (fun i => (hV i).1) hn ht hf (w+r)
  rw [inner_add_left,show ⟪w,e⟫ = _ from projected_back b e z l] at h5
  have h6 := (h5.sub h4).abs
  rw [sub_self,abs_zero] at h6
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h6.eventually (gt_mem_nhds he)] with i hi
  refine (Set.indicator_of_notMem ?_ _).symm
  change ¬ ε ≤ |gaussianAverage (U (k i)) 1 ((y i+w)+r) -
    predicted hd (U (k i)) b (k i) r (back b z (y i) l)|
  rw [add_assoc]
  exact not_le.mpr hi

def sideFailures (hd : 1 ≤ d) (U : Set (Euc d)) (b : Bool) (i : ℕ) (r : Euc d) (ε : ℝ) :=
  side b U ∩ fails hd U b i r ε

theorem side_meas {A : Set (Euc d)} (ho : IsOpen A) (b : Bool) : MeasurableSet (side b A) := by
  cases b
  · exact ho.measurableSet.compl
  · exact ho.measurableSet

theorem weight_nonneg (hd : 1 ≤ d) (hp : Projections d) {A : Set (Euc d)}
    (hA : IsFiniteVolOpen A) (b : Bool) (x : Euc d) : 0 ≤ weight b A x :=
  mul_nonneg (ind_mem _ _).1 (factor_mem_avg hd hp hA b x).1

theorem fail_volume (hd : 1 ≤ d) (hp : Projections d) {A : Set (Euc d)}
    (hA : IsFiniteVolOpen A) (b : Bool) (i : ℕ) (r : Euc d) (ε : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ x ∈ fails hd A b i r ε, δ ≤ factor b (gaussianAverage A 1 x)) :
    volume (sideFailures hd A b i r ε) < ⊤ ∧
      vol (sideFailures hd A b i r ε) ≤
        (∫ x, weight b A x * ind (fails hd A b i r ε) x) / δ := by
  let S := sideFailures hd A b i r ε
  have hf := fail_meas hd hp hA b i r ε
  have hm : MeasurableSet S := (side_meas hA.1 b).inter hf
  have hi := (tested_int hp hA
    (show Probe (ind (fails hd A b i r ε)) from ⟨measurable_const.indicator hf,ind_mem _⟩) b).1
  have h1 (x : Euc d) : S.indicator (fun _ => δ) x ≤ weight b A x * ind (fails hd A b i r ε) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, weight,ind,Set.indicator_of_mem hx.1,
        ind,Set.indicator_of_mem hx.2,one_mul,mul_one]
      exact hl x hx.2
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (weight_nonneg hd hp hA b x) (ind_mem _ _).1
  have hj : Integrable (S.indicator (fun _ => δ)) := by
    refine hi.mono' (measurable_const.indicator hm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hδ.le) x)]
    exact h1 x
  have hv := (integrableOn_const_iff (by simp)).mp ((integrable_indicator_iff hm).mp hj)
  have hvol : volume S < ⊤ := hv.resolve_left (by simp [hδ.ne'])
  have h2 := integral_mono hj hi h1
  rw [integral_indicator_const _ hm,smul_eq_mul] at h2
  exact ⟨hvol,(le_div_iff₀ hδ).mpr h2⟩

theorem fail_negligible (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (hv : Approximate U V)
    (b : Bool) (r : Euc d) {ε : ℝ} (he : 0 < ε) :
    Negligible (scale U) (fun i => sideFailures hd (U i) b i r ε) := by
  obtain ⟨δ,hδ,h⟩ := fail_weight hd hp r he
  have H (i : ℕ) := fail_volume hd hp (hU i) b i r ε hδ (h _ (hU i) _ _)
  refine ⟨Eventually.of_forall fun i => (H i).1,?_⟩
  have ht := test_limit hd hp hr hU hf hv (fail_pattern hd hp hU b r he)
    (continuous_const (y := (0:ℝ))) (by simp [ideal])
  simp only [integral_zero, sub_zero] at ht
  have ht' := ht.div_const δ
  rw [zero_div] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' ?_ ?_
  · exact Eventually.of_forall fun i => div_nonneg ENNReal.toReal_nonneg (scale_nonneg U i)
  · refine Eventually.of_forall fun i => ?_
    rw [div_right_comm _ (scale U i) δ]
    exact div_le_div_of_nonneg_right (H i).2 (scale_nonneg U i)

end Profile
end Drum
end
