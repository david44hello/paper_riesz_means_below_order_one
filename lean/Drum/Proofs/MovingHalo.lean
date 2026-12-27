-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingFit

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! The uniform bound for connected ranges. Thickening the crossing
level by a fixed radius costs O(M). Tonelli compares all larger radii. -/

theorem halo_growth (hd : 1 ≤ d) (A : Set (Euc d)) {r L : ℝ} (hr : 0 < r)
    (hL : 1 ≤ L) (hf : volume (halo A r) < ⊤) :
    volume (halo A L) < ⊤ ∧
      vol (halo A L) ≤ (((1+r)^d) / r^d * vol (halo A r)) * L^d := by
  have : NeZero d := ⟨by omega⟩
  let μ := (volume : Measure (Euc d))
  let W := {p : Euc d × Euc d | p.2 ∈ halo A r ∧ dist p.1 p.2 < L+r}
  have hw : MeasurableSet W := ((halo_open A r).preimage continuous_snd |>.inter
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)).measurableSet
  let b (s : ℝ) := μ (Metric.ball 0 s)
  have hu : μ.prod μ W ≤ b (L+r) * μ (halo A r) := by
    rw [Measure.prod_apply_symm hw, ← setLIntegral_const,
      ← lintegral_indicator (halo_open _ _).measurableSet]
    refine lintegral_mono ?_
    intro y
    by_cases hy : y ∈ halo A r
    · rw [Set.indicator_of_mem hy]
      have hsub : (fun x => (x,y)) ⁻¹' W ⊆ Metric.ball y (L+r) := fun x hx => hx.2
      refine (measure_mono hsub).trans_eq ?_
      unfold b μ
      rw [Measure.addHaar_ball _ y (by linarith : 0 ≤ L+r),
        Measure.addHaar_ball _ (0:Euc d) (by linarith : 0 ≤ L+r)]
    · rw [Set.indicator_of_notMem hy]
      have h : (fun x => (x,y)) ⁻¹' W = ∅ := by ext x; simp [W,hy]
      simp [h]
  have hl : b r * μ (halo A L) ≤ μ.prod μ W := by
    rw [Measure.prod_apply hw, ← setLIntegral_const,
      ← lintegral_indicator (halo_open _ _).measurableSet]
    refine lintegral_mono ?_
    intro x
    by_cases hx : x ∈ halo A L
    · rw [Set.indicator_of_mem hx]
      obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp hx
      have he : b r = μ (Metric.ball z r) := by
        unfold b μ
        rw [Measure.addHaar_ball _ z hr.le, Measure.addHaar_ball _ (0:Euc d) hr.le]
      rw [he]
      refine measure_mono ?_
      intro y hy
      refine ⟨Set.mem_iUnion₂.mpr ⟨z,hz,hy⟩,?_⟩
      change dist x y < L+r
      rw [Metric.mem_ball, dist_comm] at hy
      exact (dist_triangle x z y).trans_lt (add_lt_add (Metric.mem_ball.mp hx) hy)
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have h0 : b r ≠ 0 := (Metric.isOpen_ball.measure_pos μ
    ⟨0, Metric.mem_ball_self hr⟩).ne'
  have hfin : b (L+r) * μ (halo A r) < ⊤ :=
    ENNReal.mul_lt_top Metric.isBounded_ball.measure_lt_top hf
  have ht : volume (halo A L) < ⊤ := by
    by_contra! h
    have hh := hl.trans_lt (hu.trans_lt hfin)
    have he : μ (halo A L) = ⊤ := top_unique h
    simp [he,h0] at hh
  have hi := ENNReal.toReal_mono hfin.ne (hl.trans hu)
  have he (x : ℝ) (hx : 0 ≤ x) : (b x).toReal = x^d * unitBallVol d := by
    unfold b μ unitBallVol
    rw [Measure.addHaar_ball _ _ hx, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hx _)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, he r hr.le, he (L+r) (by positivity)] at hi
  change r^d * unitBallVol d * vol (halo A L) ≤ (L+r)^d * unitBallVol d * vol (halo A r) at hi
  have hu' : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hv : 0 ≤ vol (halo A r) := ENNReal.toReal_nonneg
  refine ⟨ht,?_⟩
  have h' := hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ L+r)
      (show L+r ≤ (1+r)*L by nlinarith) d) hu'.le) hv)
  rw [mul_pow] at h'
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hr d) hu')
  exact h'.trans_eq (by field_simp)

theorem crossing {U Z : Set (Euc d)} (hU : IsFiniteVolOpen U) (hZ : FullRange Z) (a : ℝ) :
    exited (smoothSet U a) Z ⊆
      halo {x | gaussianAverage U 1 x = 1/2+a} (1+radius Z) := by
  rintro x ⟨hx,z,hz,hy⟩
  have h : ContinuousOn (fun w => gaussianAverage U 1 (x+w)) Z :=
    ((gaussian_continuous hU).comp (continuous_const.add continuous_id)).continuousOn
  have hx' : 1/2+a < gaussianAverage U 1 x := hx
  obtain ⟨w, hw, he⟩ := hZ.2.1.isPreconnected.intermediate_value hz hZ.2.2 h
    (show 1/2+a ∈ Icc (gaussianAverage U 1 (x+z)) (gaussianAverage U 1 (x+0))
      from ⟨not_lt.mp hy, by simpa using hx'.le⟩)
  refine Set.mem_iUnion₂.mpr ⟨x+w,he,?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, add_sub_cancel_left]
  linarith [(radius_bound hZ.1).2 w hw]

theorem level_bound {U : ℕ → Set (Euc d)} {C : Coordinates d} {Φ : ℝ → ℝ} {a : ℕ → ℝ}
    (hmono : StrictMono Φ) (h0 : Φ 0 = 1/2) (hl : LocalFlat U C Φ)
    (hf : Flat U) (htube : TubeLaw (scale U) C)
    (ha : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop,
      let A := {x | gaussianAverage (U i) 1 x = 1/2 + a i}
      volume (halo A r) < ⊤ ∧ vol (halo A r) / scale U i ≤ 3 := by
  let b := min (Φ 1 - 1/2) (1/2 - Φ (-1)) / 4
  have hb : 0 < b := by
    unfold b
    exact div_pos (lt_min (by linarith [hmono zero_lt_one])
      (by linarith [hmono (show (-1:ℝ) < 0 by norm_num)])) (by norm_num)
  obtain ⟨r,hr,h⟩ := gaussian_uniform d hb
  obtain ⟨A,hA,hA',hs⟩ := hl 1 b zero_lt_one hb
  obtain ⟨hf',hl'⟩ := tube_constant htube (-1) 1 (by norm_num)
  refine ⟨r,hr,?_⟩
  filter_upwards [scale_pos hf,hA,hf',ht.eventually (gt_mem_nhds hb),
    (hl'.add hA').eventually (gt_mem_nhds (by norm_num : (1:ℝ) - -1 + 0 < 3))]
    with i hi hAi hfi hai hle
  let D := {x | gaussianAverage (U i) 1 x = 1/2 + a i}
  let B := band C i (fun _ => -1) (fun _ => 1)
  have H (x : Euc d) (hx : x ∉ A i) (hx' : x ∈ halo D r) : x ∈ B := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp hx'
    have he := abs_lt.mp (h (U i) y x (Metric.mem_ball.mp hxy))
    have h1 := abs_lt.mp ((hs i x hx).2 0 (by simp))
    change gaussianAverage (U i) 1 y = 1/2 + a i at hy
    simp only [inner_zero_left,add_zero] at h1
    change a i < b at hai
    have hb1 : 4*b ≤ Φ 1 - 1/2 := by unfold b; linarith [min_le_left (Φ 1 - 1/2) (1/2 - Φ (-1))]
    have hb2 : 4*b ≤ 1/2 - Φ (-1) := by unfold b; linarith [min_le_right (Φ 1 - 1/2) (1/2 - Φ (-1))]
    change -1 < C.s i x ∧ C.s i x ≤ 1
    constructor
    · by_contra! hn; linarith [hmono.monotone hn, ha i]
    · by_contra! hn; linarith [hmono hn]
  refine ⟨?_,(vol_cover hi hfi hAi H).trans (le_of_lt hle)⟩
  exact finite_part (B := B ∪ A i) (fun x hx => or_iff_not_imp_right.mpr fun hn => H x hn hx)
    (measure_union_lt_top hfi hAi)

theorem smooth_profiles (hd : 1 ≤ d) (h : LocalModels d) : SmoothedProfiles d := by
  intro U hU hf a ha ht
  obtain ⟨Φ,_,hmono,h0,hm⟩ := h
  obtain ⟨C,hl,htube⟩ := hm U hU hf
  refine ⟨⟨fun i => ⟨open_smoothSet (hU i) _, finite_smoothSet (hU i) (ha i)⟩,
    C.ν,C.normal,fun Z hz => fit_sweep hmono h0 hl hU hf htube ha ht hz, ?_⟩,
    fit_close hmono h0 hl hf htube ha ht⟩
  obtain ⟨r,hr,hb⟩ := level_bound hmono h0 hl hf htube ha ht
  refine ⟨(1+r)^d / r^d * 3, by positivity, ?_⟩
  filter_upwards [scale_pos hf,hb] with i hi hb'
  intro Z hz
  have hR : 0 ≤ radius Z := (radius_bound hz.1).1
  let A := {x | gaussianAverage (U i) 1 x = 1/2 + a i}
  obtain ⟨hfin,hgrowth⟩ := halo_growth hd A hr (le_add_of_nonneg_right hR) hb'.1
  have hv : swept (smoothSet (U i) (a i)) Z ≤ vol (halo A (1+radius Z)) :=
    measureReal_mono (crossing (hU i) hz (a i)) hfin.ne
  rw [abs_of_nonneg (div_nonneg (show 0 ≤ swept _ _ from ENNReal.toReal_nonneg) hi.le)]
  refine (div_le_div_of_nonneg_right (hv.trans hgrowth) hi.le).trans ?_
  rw [mul_div_right_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb'.2 (by positivity)) (by positivity)

end Moving
end Drum
end
