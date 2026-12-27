-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingLocal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A2. A fixed-height slice law with continuous functions of the normal
suffices. Approximate a variable strip by summing fractional cell lengths.
The endpoint errors telescope, including where the two graphs cross. -/

def slice (C : Coordinates d) (i : ℕ) (p q : ℝ) :=
  {x | p < C.s i x ∧ C.s i x ≤ q}

def SliceLaw (m : ℕ → ℝ) (C : Coordinates d) : Prop :=
  (∀ i, Measurable (C.s i) ∧ Measurable (C.n i)) ∧
  ∀ p q : ℝ, p < q →
  (∀ᶠ i in atTop, volume (slice C i p q) < ⊤) ∧
  ∀ f : Euc d → ℝ, Continuous f → (∀ n, 0 ≤ f n ∧ f n ≤ 1) →
    Tendsto (fun i => (∫ x in slice C i p q, f (C.n i x)) / m i -
      (q-p) * ∫ n, f n ∂C.ν i) atTop (𝓝 0)

def stripLength (a b : Euc d → ℝ) (r : ℝ) (n : Euc d) := max (min r (b n) - a n) 0

def fraction (a b : Euc d → ℝ) (p q : ℝ) (n : Euc d) :=
  (stripLength a b q n - stripLength a b p n) / (q-p)

variable {m : ℕ → ℝ} {C : Coordinates d} {a b : Euc d → ℝ} {p q r h : ℝ}

theorem stripLength_cont (ha : Continuous a) (hb : Continuous b) (t : ℝ) :
    Continuous (stripLength a b t) := by unfold stripLength; fun_prop

theorem fraction_mem (a b : Euc d → ℝ) (hp : p < q) (n : Euc d) :
    0 ≤ fraction a b p q n ∧ fraction a b p q n ≤ 1 := by
  unfold fraction stripLength
  rw [div_le_iff₀ (sub_pos.mpr hp)]
  exact ⟨div_nonneg (by grind) (by linarith), by grind⟩

theorem fraction_lower (a b : Euc d → ℝ) (hh : 0 < h) (n : Euc d) {s : ℝ}
    (hs : p < s ∧ s ≤ p+h) (hn : ¬ (a n < s ∧ s ≤ b n)) :
    fraction (fun y => a y+h) (fun y => b y-h) p (p+h) n = 0 := by
  unfold fraction stripLength
  exact div_eq_zero_iff.mpr (Or.inl (by grind))

theorem fraction_upper (a b : Euc d → ℝ) (hh : 0 < h) (n : Euc d) {s : ℝ}
    (hs : p < s ∧ s ≤ p+h) (hn : a n < s ∧ s ≤ b n) :
    fraction (fun y => a y-h) (fun y => b y+h) p (p+h) n = 1 := by
  unfold fraction stripLength
  rw [div_eq_iff (by linarith : p+h-p ≠ 0)]
  grind

theorem band_meas (hs : SliceLaw m C) (ha : Continuous a) (hb : Continuous b) (i : ℕ) :
    MeasurableSet (band C i a b) :=
  (measurableSet_lt (ha.measurable.comp (hs.1 i).2) (hs.1 i).1).inter
    (measurableSet_le (hs.1 i).1 (hb.measurable.comp (hs.1 i).2))

theorem slice_meas (hs : SliceLaw m C) (i : ℕ) (p q : ℝ) :
    MeasurableSet (slice C i p q) := (hs.1 i).1 measurableSet_Ioc

theorem unit_bound (hf : Continuous a) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, ‖x‖ = 1 → |a x| ≤ R := by
  obtain ⟨R,hR⟩ := (isCompact_sphere (0:Euc d) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx =>
    (show |a x| ≤ R by simpa using hR x (by simp [hx])).trans (le_max_left _ _)⟩

theorem normal_integrable (C : Coordinates d) (i : ℕ) (ha : Continuous a) :
    Integrable a (C.ν i) := by
  let := (C.normal i).1
  obtain ⟨R,_,h⟩ := unit_bound ha
  exact (integrable_const R).mono' ha.aestronglyMeasurable
    ((C.normal i).2.mono fun x hx => h x hx)

def massTo (C : Coordinates d) (a b : Euc d → ℝ) (p : ℝ) (i : ℕ) :=
  ∫ n, stripLength a b p n ∂C.ν i

def cell (C : Coordinates d) (a b : Euc d → ℝ) (p q : ℝ) (i : ℕ) :=
  slice C i p q ∩ band C i a b

theorem fraction_law (hs : SliceLaw m C) (ha : Continuous a) (hb : Continuous b) (hp : p < q) :
    Tendsto (fun i => (∫ x in slice C i p q, fraction a b p q (C.n i x)) / m i -
      (massTo C a b q i - massTo C a b p i)) atTop (𝓝 0) := by
  have hc : Continuous (fraction a b p q) :=
    ((stripLength_cont ha hb q).sub (stripLength_cont ha hb p)).div_const _
  have H := (hs.2 p q hp).2 _ hc (fraction_mem _ _ hp)
  have he (i : ℕ) : (q-p) * (∫ n, fraction a b p q n ∂C.ν i) =
      massTo C a b q i - massTo C a b p i := by
    unfold fraction massTo
    rw [integral_div, mul_div_cancel₀ _ (sub_pos.mpr hp).ne',
      integral_sub (normal_integrable C i (stripLength_cont ha hb q))
        (normal_integrable C i (stripLength_cont ha hb p))]
  simp_rw [he] at H
  exact H

def shrunken (C : Coordinates d) (a b : Euc d → ℝ) (h r : ℝ) (i : ℕ) :=
  massTo C (fun n => a n + h) (fun n => b n - h) r i

def expanded (C : Coordinates d) (a b : Euc d → ℝ) (h r : ℝ) (i : ℕ) :=
  massTo C (fun n => a n - h) (fun n => b n + h) r i

def Sandwich (m : ℕ → ℝ) (C : Coordinates d) (a b : Euc d → ℝ) (h p q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, volume (cell C a b p q i) < ⊤ ∧
    shrunken C a b h q i - shrunken C a b h p i - ε ≤ vol (cell C a b p q i) / m i ∧
    vol (cell C a b p q i) / m i ≤ expanded C a b h q i - expanded C a b h p i + ε

theorem cell_sandwich (hs : SliceLaw m C) (hm : ∀ᶠ i in atTop, 0 < m i)
    (ha : Continuous a) (hb : Continuous b) (hh : 0 < h) (p : ℝ) :
    Sandwich m C a b h p (p+h) := by
  have hp := lt_add_of_pos_right p hh
  intro ε hε
  have hL := fraction_law hs (show Continuous (fun n => a n + h) by fun_prop)
    (show Continuous (fun n => b n - h) by fun_prop) hp
  have hR := fraction_law hs (show Continuous (fun n => a n - h) by fun_prop)
    (show Continuous (fun n => b n + h) by fun_prop) hp
  filter_upwards [hm,(hs.2 _ _ hp).1,hL.eventually (lt_mem_nhds (neg_neg_of_pos hε)),
    hR.eventually (gt_mem_nhds hε)] with i hi hfi hiL hiR
  let I := slice C i p (p+h)
  let B := band C i a b
  have hB : MeasurableSet B := band_meas hs ha hb i
  have hI : MeasurableSet I := slice_meas hs _ _ _
  have hc : IntegrableOn (fun _ : Euc d => (1:ℝ)) I := integrableOn_const hfi.ne
  have hf (u v : Euc d → ℝ) (hu : Continuous u) (hv : Continuous v) :
      IntegrableOn (fun x => fraction u v p (p+h) (C.n i x)) I := by
    have hcont : Continuous (fraction u v p (p+h)) :=
      ((stripLength_cont hu hv _).sub (stripLength_cont hu hv _)).div_const _
    refine Integrable.mono' hc ((hcont.measurable.comp (hs.1 i).2).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (fraction_mem _ _ hp _).1]
    exact (fraction_mem _ _ hp _).2
  have he : vol (cell C a b p (p+h) i) =
      ∫ x in I, B.indicator (fun _ => (1:ℝ)) x := by
    rw [setIntegral_indicator hB]
    simp [I,B,vol,cell,Measure.real]
  refine ⟨finite_part inter_subset_left hfi,?_⟩
  rw [he]
  unfold shrunken expanded
  constructor
  · have H := setIntegral_mono_on
      (hf _ _ (show Continuous (fun n => a n + h) by fun_prop) (show Continuous (fun n => b n - h) by fun_prop))
      (hc.indicator hB) hI
    have HH := div_le_div_of_nonneg_right (H (by
      intro x hx
      by_cases hx' : x ∈ B
      · rw [Set.indicator_of_mem hx']
        exact (fraction_mem _ _ hp _).2
      · rw [Set.indicator_of_notMem hx',fraction_lower a b hh _ hx hx'])) hi.le
    exact le_trans (by linarith) HH
  · have H := setIntegral_mono_on (hc.indicator hB)
      (hf _ _ (show Continuous (fun n => a n - h) by fun_prop) (show Continuous (fun n => b n + h) by fun_prop)) hI
    have HH := div_le_div_of_nonneg_right (H (by
      intro x hx
      by_cases hx' : x ∈ B
      · rw [Set.indicator_of_mem hx',fraction_upper a b hh _ hx hx']
      · rw [Set.indicator_of_notMem hx']
        exact (fraction_mem _ _ hp _).1)) hi.le
    exact HH.trans (by linarith)

theorem join_sandwich (hs : SliceLaw m C) (ha : Continuous a) (hb : Continuous b)
    (h1 : Sandwich m C a b h p q) (h2 : Sandwich m C a b h q r)
    (hp : p ≤ q) (hq : q ≤ r) : Sandwich m C a b h p r := by
  intro ε hε
  filter_upwards [h1 _ (half_pos hε), h2 _ (half_pos hε)] with i hi hj
  have he : cell C a b p r i = cell C a b p q i ∪ cell C a b q r i := by
    ext x
    simp only [cell, slice, mem_inter_iff,mem_union,mem_ofPred_eq]
    grind
  have hd : Disjoint (cell C a b p q i) (cell C a b q r i) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => hy.1.1.not_ge hx.1.2
  have hm : MeasurableSet (cell C a b q r i) := (slice_meas hs _ _ _).inter (band_meas hs ha hb _)
  have hv : vol (cell C a b p r i) = vol (cell C a b p q i) + vol (cell C a b q r i) :=
    he ▸ measureReal_union hd hm hi.1.ne hj.1.ne
  rw [hv,add_div]
  exact ⟨he ▸ measure_union_lt_top hi.1 hj.1,
    by linarith [hi.2.1,hj.2.1],by linarith [hi.2.2,hj.2.2]⟩

theorem many_cells (hs : SliceLaw m C) (hm : ∀ᶠ i in atTop, 0 < m i)
    (ha : Continuous a) (hb : Continuous b) (hh : 0 < h) (p : ℝ) (N : ℕ) :
    Sandwich m C a b h p (p+N*h) := by
  induction N with
  | zero =>
    intro ε hε
    have hz (i : ℕ) : cell C a b p p i = ∅ := by
      ext x; simp [cell,slice]
    exact Eventually.of_forall fun i => by simp [hz,vol,hε.le]
  | succ N ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact join_sandwich hs ha hb ih (cell_sandwich hs hm ha hb hh _)
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hh.le)

theorem endpoint_estimate (C : Coordinates d) (i : ℕ)
    (ha : Continuous a) (hb : Continuous b) (hh : 0 < h)
    (hp : ∀ n, ‖n‖ = 1 → p ≤ a n - h) (hq : ∀ n, ‖n‖ = 1 → b n + h ≤ q) :
    let I := ∫ n, max (b n - a n) 0 ∂C.ν i
    I - 2*h ≤ shrunken C a b h q i - shrunken C a b h p i ∧
    expanded C a b h q i - expanded C a b h p i ≤ I + 2*h := by
  let := (C.normal i).1
  let g (n : Euc d) := max (b n - a n) 0
  have hi := normal_integrable C i (show Continuous g by unfold g; fun_prop)
  have H (u v : Euc d → ℝ) (hu : Continuous u) (hv : Continuous v) :
      massTo C u v q i - massTo C u v p i =
        ∫ n, stripLength u v q n - stripLength u v p n ∂C.ν i := by
    rw [integral_sub (normal_integrable C i (stripLength_cont hu hv _))
      (normal_integrable C i (stripLength_cont hu hv _))]
    rfl
  have H' (u v : Euc d → ℝ) (hu : Continuous u) (hv : Continuous v) :=
    (normal_integrable C i (stripLength_cont hu hv q)).sub
      (normal_integrable C i (stripLength_cont hu hv p))
  dsimp only
  unfold shrunken expanded
  constructor
  · have h1 : (∫ n, g n ∂C.ν i) - 2*h = ∫ n, g n - 2*h ∂C.ν i := by
      rw [integral_sub hi (integrable_const _)]; simp
    unfold g at h1
    rw [H _ _ (show Continuous (fun n => a n + h) by fun_prop) (show Continuous (fun n => b n - h) by fun_prop), h1]
    refine integral_mono_ae (hi.sub (integrable_const _))
      (H' _ _ (show Continuous (fun n => a n + h) by fun_prop) (show Continuous (fun n => b n - h) by fun_prop)) ?_
    filter_upwards [(C.normal i).2] with n hn
    have := hp n hn
    have := hq n hn
    simp only [stripLength]
    grind
  · have h1 : (∫ n, g n ∂C.ν i) + 2*h = ∫ n, g n + 2*h ∂C.ν i := by
      rw [integral_add hi (integrable_const _)]; simp
    unfold g at h1
    rw [H _ _ (show Continuous (fun n => a n - h) by fun_prop) (show Continuous (fun n => b n + h) by fun_prop), h1]
    refine integral_mono_ae (H' _ _ (show Continuous (fun n => a n - h) by fun_prop) (show Continuous (fun n => b n + h) by fun_prop))
      (hi.add (integrable_const _)) ?_
    filter_upwards [(C.normal i).2] with n hn
    have := hp n hn
    have := hq n hn
    simp only [stripLength]
    grind

theorem tube_of_slices (hs : SliceLaw m C) (hm : ∀ᶠ i in atTop, 0 < m i) :
    TubeLaw m C := by
  intro a b ha hb
  obtain ⟨R,hR,hr⟩ := unit_bound ha
  obtain ⟨T,hT,ht⟩ := unit_bound hb
  have H (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, volume (band C i a b) < ⊤ ∧
      |vol (band C i a b)/m i - (∫ n, max (b n - a n) 0 ∂C.ν i)| < ε := by
    let h := ε/4
    have hh : 0 < h := by unfold h; positivity
    let p := -R-h
    obtain ⟨N,hN⟩ := exists_nat_gt ((T+h-p)/h)
    have hp (n : Euc d) (hn : ‖n‖ = 1) : p ≤ a n - h :=
      sub_le_sub ((abs_le.mp (hr n hn)).1) le_rfl
    have hq (n : Euc d) (hn : ‖n‖ = 1) : b n + h ≤ p + N*h := by
      linarith [(div_lt_iff₀ hh).mp hN, (abs_le.mp (ht n hn)).2]
    filter_upwards [many_cells hs hm ha hb hh p N h hh] with i hi
    have heq : cell C a b p (p+N*h) i = band C i a b := by
      apply inter_eq_self_of_subset_right
      intro x hx
      have hx1 := hp _ (C.unit i x)
      have hx2 := hq _ (C.unit i x)
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [heq] at hi
    have hend := endpoint_estimate C i ha hb hh hp hq
    refine ⟨hi.1,abs_lt.mpr ?_⟩
    have h4 : ε = 4*h := by unfold h; ring
    constructor <;> linarith only [hend.1,hend.2,hi.2.1,hi.2.2,hh,h4]
  refine ⟨(H 1 zero_lt_one).mono fun _ hi => hi.1, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [H ε he] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi.2

end Moving
end Drum
end
