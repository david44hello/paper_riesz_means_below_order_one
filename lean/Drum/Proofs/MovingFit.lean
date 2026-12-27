-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingStrip

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Swept volume from the local profile, by sandwiching the exit strip. -/

variable {U : ℕ → Set (Euc d)} {C : Coordinates d} {Φ : ℝ → ℝ} {a : ℕ → ℝ}
  {Z : Set (Euc d)}

def stages (U : ℕ → Set (Euc d)) (a : ℕ → ℝ) (i : ℕ) := smoothSet (U i) (a i)

theorem fit_signs (hmono : StrictMono Φ) (h0 : Φ 0 = 1/2) (hl : LocalFlat U C Φ)
    (ha : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop (𝓝 0))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ A : ℕ → Set (Euc d), Limit (scale U) (fun i => vol (A i)) 0 ∧
      ∀ᶠ i in atTop, volume (A i) < ⊤ ∧ ∀ x ∉ A i,
        (x ∈ U i ↔ 0 < C.s i x) ∧ ∀ z : Euc d, ‖z‖ ≤ R →
          (ε < C.s i x + ⟪z,C.n i x⟫ → x+z ∈ stages U a i) ∧
          (x+z ∈ stages U a i → -ε < C.s i x + ⟪z,C.n i x⟫) := by
  let b := min (Φ ε - 1/2) (1/2 - Φ (-ε)) / 2
  have hb : 0 < b := by
    unfold b
    exact half_pos (lt_min (sub_pos.mpr (by linarith [hmono hε]))
      (sub_pos.mpr (by linarith [hmono (neg_neg_of_pos hε)])))
  obtain ⟨A,hA,hA',hf⟩ := hl R b hR hb
  refine ⟨A,hA',?_⟩
  filter_upwards [hA,ht.eventually (gt_mem_nhds hb)] with i hi hi'
  refine ⟨hi,?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := hf i x hx
  refine ⟨h1,?_⟩
  intro z hz
  have hh := abs_lt.mp (h2 z hz)
  change a i < b at hi'
  change (_ → 1/2 + a i < gaussianAverage (U i) 1 (x+z)) ∧
    (1/2 + a i < gaussianAverage (U i) 1 (x+z) → _)
  have hb1 : 2*b ≤ Φ ε - 1/2 := by unfold b; linarith [min_le_left (Φ ε - 1/2) (1/2 - Φ (-ε))]
  have hb2 : 2*b ≤ 1/2 - Φ (-ε) := by unfold b; linarith [min_le_right (Φ ε - 1/2) (1/2 - Φ (-ε))]
  constructor
  · intro h
    linarith [hmono h]
  · intro h
    by_contra! hn
    linarith [hmono.monotone hn, ha i]

theorem vol_cover {A B D : Set (Euc d)} {m : ℝ} (hm : 0 < m)
    (hb : volume B < ⊤) (hd : volume D < ⊤) (h : ∀ x ∉ D, x ∈ A → x ∈ B) :
    vol A / m ≤ vol B / m + vol D / m := by
  rw [← add_div]
  have hs : A ⊆ B ∪ D := by
    intro x hx
    exact or_iff_not_imp_right.mpr fun hn => h x hn hx
  exact div_le_div_of_nonneg_right ((measureReal_mono hs (measure_union_lt_top hb hd).ne).trans
    (measureReal_union_le _ _)) hm.le

theorem fit_close (hmono : StrictMono Φ) (h0 : Φ 0 = 1/2) (hl : LocalFlat U C Φ)
    (hf : Flat U) (htube : TubeLaw (scale U) C)
    (ha : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop (𝓝 0)) :
    Close (scale U) (stages U a) U := by
  suffices H : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      vol (stages U a i \ U i) / scale U i < ε ∧ vol (U i \ stages U a i) / scale U i < ε by
    have h1 (A : ℕ → Set (Euc d)) (h : ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, vol (A i) / scale U i < ε) :
        Limit (scale U) (fun i => vol (A i)) 0 :=
      tendsto_order.2 ⟨fun _ hx => Eventually.of_forall fun i =>
        hx.trans_le (div_nonneg ENNReal.toReal_nonneg (scale_nonneg U i)), h⟩
    exact ⟨h1 _ (fun ε hε => (H ε hε).mono fun _ hi => hi.1),
      h1 _ (fun ε hε => (H ε hε).mono fun _ hi => hi.2)⟩
  intro ε hε
  let u := ε/4
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨A,hA,hs⟩ := fit_signs hmono h0 hl ha ht zero_lt_one hu
  obtain ⟨hb,htb⟩ := tube_constant htube (-u) u (by linarith)
  have hlim := htb.add hA
  filter_upwards [scale_pos hf,hs,hb,hlim.eventually (gt_mem_nhds
    (show u - -u + 0 < ε by unfold u; linarith))] with i hi hsi hbi hj
  constructor
  · refine lt_of_le_of_lt (vol_cover hi hbi hsi.1 ?_) hj
    intro x hx hy
    obtain ⟨h1,h2⟩ := hsi.2 x hx
    have hz := h2 0 (by simp)
    simp only [inner_zero_left, add_zero] at hz
    exact ⟨hz.2 hy.1, (not_lt.mp (mt h1.mpr hy.2)).trans hu.le⟩
  · refine lt_of_le_of_lt (vol_cover hi hbi hsi.1 ?_) hj
    intro x hx hy
    obtain ⟨h1,h2⟩ := hsi.2 x hx
    have hz := h2 0 (by simp)
    simp only [inner_zero_left, add_zero] at hz
    exact ⟨(neg_neg_of_pos hu).trans (h1.mp hy.1), not_lt.mp (mt hz.1 hy.2)⟩

theorem fit_sweep (hmono : StrictMono Φ) (h0 : Φ 0 = 1/2) (hl : LocalFlat U C Φ)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (htube : TubeLaw (scale U) C)
    (ha : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop (𝓝 0)) (hZ : Sample Z) :
    Tendsto (fun i => swept (stages U a i) Z / scale U i - meanWidth (C.ν i) Z) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let u := ε/5
  have hu : 0 < u := by unfold u; positivity
  have h5 : 4*u < ε := by unfold u; linarith
  obtain ⟨hr,hz⟩ := radius_bound (sample_compact hZ)
  obtain ⟨A,hA,hs⟩ := fit_signs hmono h0 hl ha ht
    (show 0 < radius Z + 1 by linarith) hu
  obtain ⟨hu',hl',hb⟩ := strip_volume htube hZ u hu
  filter_upwards [scale_pos hf,hs,hu',hl',hb,hA.eventually (gt_mem_nhds hu)]
    with i hi hsi hbi _ hh hAi
  have H1 : swept (stages U a i) Z / scale U i ≤
      vol (strip C Z (-u) u i)/scale U i + vol (A i) / scale U i := by
    refine vol_cover hi hbi hsi.1 ?_
    rintro x hx ⟨h1,z,h2,h3⟩
    have h := (hsi.2 x hx).2
    have h4 := h 0 (by simp; linarith)
    simp only [inner_zero_left, add_zero] at h4
    have h5' := not_lt.mp (mt (h z (by linarith [hz z h2])).1 h3)
    obtain ⟨_,_,_,h6⟩ := width_attained hZ (C.n i x)
    exact ⟨h4.2 h1, by linarith [h6 z h2]⟩
  have H2 : vol (strip C Z u (-u) i)/scale U i ≤
      swept (stages U a i) Z / scale U i + vol (A i) / scale U i := by
    refine vol_cover hi (finite_part inter_subset_left (finite_smoothSet (hU i) (ha i))) hsi.1 ?_
    intro x hx hstrip
    have h := (hsi.2 x hx).2
    have h4 := h 0 (by simp; linarith)
    simp only [inner_zero_left, add_zero] at h4
    obtain ⟨z,h2,h3,_⟩ := width_attained hZ (C.n i x)
    refine ⟨h4.1 hstrip.1,z,h2,?_⟩
    intro hmem
    have h5' := (h z (by linarith [hz z h2])).2 hmem
    have h6 : C.s i x ≤ width Z (C.n i x) + -u := hstrip.2
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hh.1,hh.2]

end Moving
end Drum
end
