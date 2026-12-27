-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingAverage

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A6 sufficiency from the variational cutoff and the heat bridge. -/
variable {U S O : ℕ → Set (Euc d)} {m : ℕ → ℝ}

theorem model_loss (hj : HeatTraceComparison) (hd : 1 ≤ d) (hr : Resolution d)
    (hw : PathLaws d) (hm : ∀ᶠ i in atTop, 0 < m i) (h : SweepProfile m O) :
    Limit m (fun i => loss (O i) 1) 1 := by
  obtain ⟨P⟩ := hw .trace (by simp) 6 (by norm_num)
  have H := sweep_average P none h
  rw [P.full] at H
  have ho : ∀ᶠ i in atTop, IsFiniteVolOpen (O i) := by
    filter_upwards [H.eventually (lt_mem_nhds (coeff_pos .trace (by norm_num : (0:ℝ) < 6)))]
      with i hi
    refine ⟨(h.1 i).1, ?_, (h.1 i).2⟩
    by_contra hn
    have hv : volume (O i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
    have he (Z : Set (Euc d)) : swept (O i) Z = 0 := by
      unfold swept vol exited
      rw [measure_mono_null inter_subset_left hv, ENNReal.toReal_zero]
    simp [he] at hi
  have ht := loss_from_two (Y := O) hj hd hr ho hm (t := 1) (hB := by
    intro s hs
    obtain ⟨Q⟩ := hw .content (by simp) s hs
    have H' := sweep_average Q none h
    rw [Q.full] at H'
    refine H'.congr' ?_
    filter_upwards [ho] with i hi
    rw [Q.killing _ hi]; rfl) (hJ := by
      refine H.congr' ?_
      filter_upwards [ho] with i hi
      rw [P.killing _ hi]; rfl) zero_lt_one
  rwa [Real.sqrt_one] at ht

theorem small_loss (hj : HeatTraceComparison) (hd : 1 ≤ d) (hr : Resolution d)
    (hk : KernelLaw d) (hS : ∀ i, IsFiniteVolOpen (S i)) (h1 : ∀ i, U i ⊆ S i)
    (hvol : Limit (scale U) (fun i => vol (S i) - vol (U i)) 0)
    (hlim : Limit (scale U) (fun i => loss (S i) 1) 1)
    (hp : SmoothedProfiles d) (hc : CompactCracks d) (hw : PathLaws d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (h : SmallCracks U) :
    Limit (scale U) (fun i => loss (U i) 1) 1 := by
  obtain ⟨a,ha,ht,hs⟩ := diagonal hf h
  let O i := smoothSet (U i) (a i)
  let K i := cracks (U i) 1 (a i)
  obtain ⟨ho,hv⟩ := hp U hU hf a (fun i => (ha i).1.le) ht
  have hl := model_loss hj hd hr hw (scale_pos hf) ho
  apply tendsto_order.2
  constructor
  · intro b hb
    have H := hlim.sub hvol
    rw [sub_zero] at H
    filter_upwards [scale_pos hf,H.eventually (lt_mem_nhds hb)] with i hi hbi
    refine lt_of_lt_of_le hbi ?_
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hi.le
    have H' := gap_resolvent_nonneg hr hk (hS i) (hU i) (h1 i) zero_lt_one
    simp only [gap,Heat.value] at H'
    linarith
  · intro b hb
    let t := (b-1)/2
    have ht' : 0 < t := half_pos (sub_pos.mpr hb)
    obtain ⟨M,hM⟩ := loss_cut_bound (d := d) ht'
    have H := ((hl.add hv.2).const_mul (1+t)).add (hs.const_mul M)
    rw [mul_zero,add_zero,add_zero,mul_one] at H
    filter_upwards [scale_pos hf,H.eventually (gt_mem_nhds
      (show 1+t < b by unfold t; linarith))] with i hi hu
    have hk := hc _ (hU i) (a i) (ha i).1 (ha i).2
    have h0 : O i \ U i ⊆ K i := by
      intro x hx
      refine ⟨hx.2, ?_⟩
      exact le_of_lt (show 1/2 + a i < gaussianAverage (U i) 1 x from hx.1)
    have h1 := hM (O i) (U i) (K i) (ho.1 i).1 (ho.1 i).2 (hU i) hk h0
    have hu' := div_le_div_of_nonneg_right h1 hi.le
    rw [add_div,mul_div_assoc,add_div,mul_div_assoc] at hu'
    exact lt_of_le_of_lt hu' hu

theorem of_gap_limit {q : Heat} {t : ℝ} (h : Limit m (fun i => gap q (S i) (U i) t) 0)
    (hv : Limit m (fun i => vol (S i) - vol (U i)) 0)
    (hl : Limit m (fun i => q.value (S i) t) (q.coeff t)) :
    Limit m (fun i => q.value (U i) t) (q.coeff t) := by
  have H := (h.add hl).sub hv
  rw [zero_add,sub_zero] at H
  refine H.congr fun i => ?_
  unfold gap
  ring

theorem small_heat (hj : HeatTraceComparison) (hdi : 1 ≤ d)
    (hp : SmoothedProfiles d) (hc : CompactCracks d) (hw : PathLaws d)
    (hr : Resolution d) (hk : KernelLaw d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (h : SmallCracks U)
    (q : Heat) (t : ℝ) (ht : 0 < t) :
    Limit (scale U) (fun i => q.value (U i) t) (q.coeff t) := by
  let O i := smoothSet (U i) 0
  let S i := U i ∪ O i
  obtain ⟨hO,hv⟩ := hp U hU hf (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
  have h1 (i : ℕ) : U i ⊆ S i := subset_union_left
  have h2 (i : ℕ) : O i ⊆ S i := subset_union_right
  have hS (i : ℕ) : IsFiniteVolOpen (S i) :=
    ⟨(hU i).1.union (hO.1 i).1, (hU i).2.1.trans_le (measure_mono (h1 i)),
      measure_union_lt_top (hU i).2.2 (hO.1 i).2⟩
  have hv' : Limit (scale U) (fun i => vol (S i \ U i)) 0 := by
    have he (i : ℕ) : S i \ U i = O i \ U i := by unfold S; ext; simp
    simp_rw [he]
    exact hv.1
  have hl := enlarged_heat hj hdi hr hp hw hU hf hS h1 h2 hv'
  have hvol := vol_difference hU hS h1 hv'
  have hlim := hl .resolvent 1 zero_lt_one
  simp only [Heat.value,Heat.coeff,Real.sqrt_one] at hlim
  have hloss := small_loss hj hdi hr hk hS h1 hvol hlim hp hc hw hU hf h
  have hd : Limit (scale U) (fun i => gap .resolvent (S i) (U i) 1) 0 := by
    have H := (hvol.add hloss).sub (hl .resolvent 1 zero_lt_one)
    simp only [Heat.coeff,Real.sqrt_one,zero_add,sub_self] at H
    unfold Limit
    simp only [gap,sub_div,add_div,Heat.value] at H ⊢
    exact H
  have hb := fun b (hpos : 0 < b) => gap_limit_content hr hk hS hU h1 (scale_pos hf)
    (hl .content) hd hpos
  have B (b : ℝ) (hp : 0 < b) := of_gap_limit (hb b hp) hvol (hl .content b hp)
  cases q with
  | content => exact B t ht
  | trace =>
    exact of_gap_limit (gap_limit_trace hk hS hU h1 (scale_pos hf) hb
      (fun i => gap_nonneg_trace hk (hS i) (hU i) (h1 i) ht) ht) hvol (hl .trace t ht)
  | resolvent =>
    exact average_loss (Y := U) hr (Eventually.of_forall hU) (scale_pos hf) B
      ((hloss.eventually
        (gt_mem_nhds (by norm_num : (1:ℝ)<2))).mono fun _ hi => le_of_lt hi) ht

end Moving
end Drum
end
