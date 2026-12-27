-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileScalar
public import Drum.Proofs.MovingGaussian

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Quantiles on the open unit interval. -/

def quantile (a : ℝ) := (Ioo (0:ℝ) 1).indicator (Function.invFun cdf) a

theorem cdf_surj {a : ℝ} (ha : 0 < a) (ha' : a < 1) : a ∈ Set.range cdf := by
  obtain ⟨x,hx⟩ := (cdf_bot.eventually (gt_mem_nhds ha)).exists
  obtain ⟨y,hy⟩ := (cdf_top.eventually (lt_mem_nhds ha')).exists
  have h : cdf x < cdf y := lt_trans hx hy
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (cdf_mono.lt_iff_lt.mp h).le
    cdf_cont.continuousOn (show a ∈ Icc (cdf x) (cdf y) from ⟨le_of_lt hx,le_of_lt hy⟩)
  exact ⟨s,hs⟩

theorem cdf_quantile {a : ℝ} (ha : 0 < a) (ha' : a < 1) : cdf (quantile a) = a := by
  rw [quantile, Set.indicator_of_mem (show a ∈ Ioo (0:ℝ) 1 from ⟨ha,ha'⟩)]
  exact Function.invFun_eq (cdf_surj ha ha')

theorem quantile_cdf (a : ℝ) : quantile (cdf a) = a :=
  cdf_mono.injective (cdf_quantile (cdf_pos _) (cdf_lt _))

theorem quantile_cont {a : ℝ} (ha : 0 < a) (ha' : a < 1) : ContinuousAt quantile a := by
  have h : ∀ᶠ x in 𝓝 a, cdf (quantile x) = x := by
    filter_upwards [lt_mem_nhds ha,gt_mem_nhds ha'] with x hx hy using cdf_quantile hx hy
  apply tendsto_order.2
  constructor
  · intro b hb
    have hb' := cdf_mono hb
    rw [cdf_quantile ha ha'] at hb'
    filter_upwards [h,lt_mem_nhds hb'] with x hx hx'
    rw [← cdf_mono.lt_iff_lt,hx]
    exact hx'
  · intro b hb
    have hb' := cdf_mono hb
    rw [cdf_quantile ha ha'] at hb'
    filter_upwards [h,gt_mem_nhds hb'] with x hx hx'
    rw [← cdf_mono.lt_iff_lt,hx]
    exact hx'

theorem G_pos (z : Euc d) : 0 < G z := by unfold G; positivity

theorem G_even (z : Euc d) : G (-z) = G z := by simp [G]

theorem avg_as_integral (U : Set (Euc d)) (x : Euc d) :
    gaussianAverage U 1 x = ∫ y in U, G (x-y) := by
  simp [gaussianAverage,G,integral_div]

theorem avg_as_shift (U : Set (Euc d)) (ho : IsOpen U) (x : Euc d) :
    gaussianAverage U 1 x = ∫ z, G z * ind U (x+z) := by
  rw [avg_as_integral, ← integral_indicator ho.measurableSet, ← integral_add_left_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro z

  by_cases h : x+z ∈ U <;> simp [h,ind,G_even,show x-(x+z) = -z by abel]

theorem avg_range (hd : 1 ≤ d) (hp : Projections d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (x : Euc d) :
    0 < gaussianAverage U 1 x ∧ gaussianAverage U 1 x < 1 := by
  have : NeZero d := ⟨by omega⟩
  have hv : 0 < volume Uᶜ := by
    by_contra! hn
    have he : volume Uᶜ = 0 := nonpos_iff_eq_zero.mp hn
    have h : volume (Set.univ : Set (Euc d)) < ⊤ := by
      rw [← union_compl_self U]
      exact measure_union_lt_top hU.2.2 (by simp [he])
    simp at h
  have hi := hp.1.comp_sub_left x
  have h (A : Set (Euc d)) (ha : 0 < volume A) : 0 < ∫ y in A, G (x-y) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (G_pos _).le) hi.integrableOn]
    have he : Function.support (fun y => G (x-y)) = univ :=
      eq_univ_of_forall (fun _ => (G_pos _).ne')
    simpa [he] using ha
  have hm := integral_add_compl hU.1.measurableSet hi
  rw [integral_sub_left_eq_self G volume x, hp.2.2.1] at hm
  rw [avg_as_integral]
  exact ⟨h U hU.2.1, by linarith [h Uᶜ hv]⟩

def height (U : Set (Euc d)) (x : Euc d) := quantile (gaussianAverage U 1 x)

theorem height_cont (hd : 1 ≤ d) (hp : Projections d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) : Continuous (height U) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨h1,h2⟩ := avg_range hd hp hU x
  exact (quantile_cont h1 h2).comp (gaussian_continuous hU).continuousAt

end Profile
end Drum
end
