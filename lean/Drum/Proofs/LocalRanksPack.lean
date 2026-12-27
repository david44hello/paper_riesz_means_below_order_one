-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksGain

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}


/-- A finite packing of admissible blocks that meets every admissible block. -/
theorem maximal_pack (P : Finset ℕ → Prop) (n : ℕ)
    (hb : ∀ s, P s → s ⊆ Finset.range n) (hn : ∀ s, P s → s.Nonempty) :
    ∃ f : Finset (Finset ℕ), (∀ s ∈ f, P s) ∧ (↑f : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ s, P s → ∃ t ∈ f, ¬ Disjoint s t := by
  let a := (Finset.range n).powerset.filter P
  let good := a.powerset.filter fun f : Finset (Finset ℕ) => (↑f : Set (Finset ℕ)).PairwiseDisjoint id
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨f,hf,hmax⟩ := good.exists_max_image Finset.card hne
  obtain ⟨hsub,hpair⟩ := Finset.mem_filter.mp hf
  have hfa := Finset.mem_powerset.mp hsub
  refine ⟨f, fun s hs => (Finset.mem_filter.mp (hfa hs)).2, hpair, ?_⟩
  intro s hs
  by_contra! h
  have hs' : s ∉ f := by
    intro hs'
    obtain ⟨i,hi⟩ := hn s hs
    exact Finset.disjoint_left.mp (h s hs') hi hi
  have hi : insert s f ∈ good := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hb s hs), hs⟩) hfa), ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl|hu' <;> rcases Finset.mem_insert.mp hv with rfl|hv'
    · exact (huv rfl).elim
    · exact h v hv'
    · exact (h u hu').symm
    · exact hpair hu' hv' huv
  exact (Nat.not_succ_le_self f.card) (by simpa [Finset.card_insert_of_notMem hs'] using hmax _ hi)

def ints (a b : ℝ) := Finset.Icc ⌈a⌉₊ ⌊b⌋₊

theorem ints_size {a b : ℝ} (ha : 0 < a) (hw : 16 ≤ b - a) :
    ⌈a⌉₊ ≤ ⌊b⌋₊ ∧ 15 / 16 * (b - a) ≤ ((ints a b).card : ℝ) := by
  have h1 := Nat.ceil_lt_add_one ha.le
  have h2 := Nat.lt_floor_add_one b
  have h : ⌈a⌉₊ ≤ ⌊b⌋₊ := by
    exact_mod_cast (show (⌈a⌉₊ : ℝ) ≤ ⌊b⌋₊ by linarith)
  refine ⟨h, ?_⟩
  rw [ints, Nat.card_Icc, Nat.cast_sub (by omega : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1)]
  push_cast
  linarith

theorem ints_bounds {a b : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ∈ ints a b) :
    a ≤ j ∧ (j : ℝ) ≤ b := by
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hj
  have hb : 0 ≤ b := by
    by_contra! hn
    rw [Nat.floor_of_nonpos hn.le] at hh
    exact (not_le.mpr ha) (by simpa using (Nat.ceil_le.mp (hl.trans hh)))
  exact ⟨Nat.ceil_le.mp hl, (Nat.le_floor_iff hb).mp hh⟩


variable {ε b y : ℝ}

theorem width_eq (U : Set (Euc d)) (ε x : ℝ) :
    upper U ε x - lower U ε x = ε / 4 * (x * correctionRatio U x) := by
  unfold lower upper
  ring

theorem overlap_dist (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U) (hε : 0 < ε)
    (he : ε < 1 / 2) (hx : 0 < x) (hxy : x ≤ y) (hq : correctionRatio U x ≤ 1 / 8)
    (hi : lower U ε y ≤ upper U ε x) :
    y - x ≤ 5 / 4 * (upper U ε x - lower U ε x) := by
  have hq' := ratio_anti hU hM hx hxy
  have hdiff : y * correctionRatio U y - x * correctionRatio U x ≤ (y - x) / 8 := by
    linarith only [mul_le_mul_of_nonneg_left hq' (hx.trans_le hxy).le,
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hxy)]
  have h1 := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 1 - ε / 2 by linarith)
  unfold lower upper at *
  linarith only [h1, hi, mul_nonneg hε.le (sub_nonneg.mpr hxy), hxy]

theorem overlap_abs (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    (hε : 0 < ε) (he : ε < 1 / 2) (hx : 0 < x) (hy : 0 < y)
    (hqx : correctionRatio U x ≤ 1 / 8) (hqy : correctionRatio U y ≤ 1 / 8)
    (hi : lower U ε y ≤ upper U ε x) (hi' : lower U ε x ≤ upper U ε y) :
    |x - y| ≤ 5 / 4 * (upper U ε y - lower U ε y) := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    apply (overlap_dist hU hM hε he hx h hqx hi).trans
    rw [width_eq, width_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (step_mono hd hU hM hx h) (by positivity)) (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact overlap_dist hU hM hε he hy h hqy hi'


/-- Measure the covered levels in a coordinate with Lipschitz constant one.
The record set need not itself be measurable. -/
def Rich (B : Set ℝ) (total : ℝ) : Prop :=
  ∃ (v : ℝ → ℝ) (l u : ℝ), total ≤ u - l ∧ Set.Ioo l u ⊆ v '' B ∧
    ∀ x ∈ B, ∀ y ∈ B, |v x - v y| ≤ |x - y|

theorem cover_card {f : Finset (Finset ℕ)} {l u : ℝ} {v : Finset ℕ → ℝ}
    (h : ∀ z ∈ Set.Ioo l u, ∃ s ∈ f, |z - v s| ≤ 3 / 2 * s.card)
    (hd : (↑f : Set (Finset ℕ)).PairwiseDisjoint id) :
    u - l ≤ 3 * (f.biUnion id).card := by
  let I := fun s : Finset ℕ => Set.Icc (v s - 3 / 2 * s.card) (v s + 3 / 2 * s.card)
  have hs : Set.Ioo l u ⊆ ⋃ s ∈ f, I s := by
    intro z hz
    obtain ⟨s, hsf, hs⟩ := h z hz
    rw [abs_le] at hs
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, by
      show v s - 3 / 2 * s.card ≤ z ∧ z ≤ v s + 3 / 2 * s.card
      constructor <;> linarith⟩
  have hvol : ∀ s, volume.real (I s) = 3 * s.card := by
    intro s
    unfold I
    rw [Real.volume_real_Icc, max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) s.card])]
    ring
  have hf : ∀ g : Finset (Finset ℕ), IsCompact (⋃ s ∈ g, I s) := by
    intro g
    induction g using Finset.induction_on with
    | empty => simp
    | @insert s g _ ih =>
      simp only [Finset.set_biUnion_insert]
      exact isCompact_Icc.union ih
  have h1 := (measureReal_mono (μ := volume) hs (hf f).measure_lt_top.ne).trans
    (measureReal_biUnion_finset_le f I)
  simp only [Real.volume_real_Ioo, hvol, ← Finset.mul_sum] at h1
  rw [Finset.card_biUnion hd, Nat.cast_sum]
  exact le_trans (le_max_left _ _) h1


/-- Packing step in A7.1. From large record image to many disjoint
integer intervals. The blocks are all selected from the original intervals. -/
theorem pack (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    (hε : 0 < ε) (he : ε < 1 / 2) {B : Set ℝ}
    (hB : Rich B (ε * (b - 1) * baseRank U / 1280))
    (hx : ∀ x ∈ B, 0 < x)
    (hlo : ∀ x ∈ B, baseRank U ≤ lower U ε x)
    (hhi : ∀ x ∈ B, upper U ε x ≤ b * baseRank U)
    (hq : ∀ x ∈ B, correctionRatio U x ≤ 1 / 8)
    (hw : ∀ x ∈ B, 16 ≤ upper U ε x - lower U ε x)
    (hw' : ∀ x ∈ B, ε * baseRank U * correctionRatio U (b * baseRank U) / 4 ≤
      upper U ε x - lower U ε x)
    (hg : ∀ x ∈ B, ∀ j : ℕ, lower U ε x ≤ j → j ≤ upper U ε x → LocalGain U ε j) :
    LocalBlocks U b ε := by
  let block := fun x => ints (lower U ε x) (upper U ε x)
  let P := fun s : Finset ℕ => ∃ x ∈ B, s = block x
  have hp := fun x hx' => (base_pos hU).trans_le (hlo x hx')
  have size := fun x hx' => ints_size (hp x hx') (hw x hx')
  have hb : ∀ s, P s → s ⊆ Finset.range (⌊b * baseRank U⌋₊ + 1) := by
    rintro s ⟨x,hx',rfl⟩ j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.mem_Icc.mp hj).2.trans (Nat.floor_mono (hhi x hx'))))
  have hn : ∀ s, P s → s.Nonempty := by
    rintro s ⟨x,hx',rfl⟩
    exact ⟨_, Finset.mem_Icc.mpr ⟨le_rfl, (size x hx').1⟩⟩
  obtain ⟨f,hf,hdis,hmax⟩ := maximal_pack P _ hb hn
  refine ⟨f, ?_, fun s hs t ht h => hdis hs ht h, ?_⟩
  · intro s hs
    obtain ⟨x,hx',rfl⟩ := hf s hs
    obtain ⟨h1,h2⟩ := size x hx'
    have hu : 0 ≤ upper U ε x := by linarith [hw x hx', hp x hx']
    refine ⟨_, _, h1, rfl, (hlo x hx').trans (Nat.le_ceil _),
      (Nat.floor_le hu).trans (hhi x hx'), ?_, ?_⟩
    · change _ ≤ ((ints _ _).card : ℝ)
      linarith only [h2, hw x hx', hw' x hx']
    intro j hj
    exact hg x hx' j (ints_bounds (hp x hx') hj).1 (ints_bounds (hp x hx') hj).2
  obtain ⟨v,l,u,htotal,hcover,hlip⟩ := hB
  choose! t ht heq using hf
  have hcover' : ∀ z ∈ Set.Ioo l u, ∃ s ∈ f, |z - v (t s)| ≤ 3 / 2 * s.card := by
    intro z hz
    obtain ⟨x,hx',rfl⟩ := hcover hz
    obtain ⟨s,hs,hh⟩ := hmax (block x) ⟨x,hx',rfl⟩
    refine ⟨s,hs,(hlip x hx' _ (ht s hs)).trans ?_⟩
    obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp hh
    rw [heq s hs] at hj'
    conv_rhs => rw [heq s hs]
    have hy := ht s hs
    obtain ⟨hlx,hux⟩ := ints_bounds (hp x hx') hj
    obtain ⟨hly,huy⟩ := ints_bounds (hp _ hy) hj'
    apply (overlap_abs hd hU hM hε he (hx _ hx') (hx _ hy) (hq _ hx') (hq _ hy)
      (hly.trans hux) (hlx.trans huy)).trans
    unfold block
    linarith only [(size _ hy).2, hw _ hy]
  have hcard := cover_card (v := fun s => v (t s)) hcover' hdis
  linarith only [hcard, htotal, Nat.cast_nonneg (α := ℝ) (f.biUnion id).card]


def leftEdge (b : ℝ) := 1 + (b - 1) / 8

def InWindow (U : Set (Euc d)) (b x : ℝ) :=
  leftEdge b * baseRank U ≤ x ∧ x ≤ b * baseRank U

theorem window_lo (hb : 1 < b) (hU : IsFiniteVolOpen U) (h : InWindow U b x) :
    baseRank U ≤ x :=
  (le_mul_of_one_le_left (base_pos hU).le (by unfold leftEdge; linarith)).trans h.1

theorem window_lower (hb : 1 < b) (hU : IsFiniteVolOpen U)
    (hM : 0 < sizeAtOne U) (hε : 0 < ε) (h : InWindow U b x)
    (hsmall : correctionRatio U (baseRank U) ≤ (b - 1) / (8 * b)) :
    baseRank U ≤ lower U ε x := by
  have hx := (base_pos hU).trans_le (window_lo hb hU h)
  have hq := ratio_pos hU hM hx
  have h1 := (ratio_anti hU hM (base_pos hU) (window_lo hb hU h)).trans hsmall
  have h2 := (le_div_iff₀ (by linarith : 0 < 8 * b)).mp h1
  have h3 := mul_le_mul_of_nonneg_right h2 (base_pos hU).le
  have h4 := mul_le_mul_of_nonneg_right h.2 hq.le
  have h5 := h.1
  unfold leftEdge at h5
  unfold lower
  linarith only [h3,h4,h5,mul_pos hε (mul_pos hx hq)]

def GoodScales (U : Set (Euc d)) (b ε : ℝ) :=
  0 < sizeAtOne U ∧ 1 < baseRank U ∧ Large U ε ∧
    correctionRatio U (baseRank U) ≤ 1 / 8 ∧
    correctionRatio U (baseRank U) ≤ (b - 1) / (8 * b) ∧
    16 ≤ ε * baseRank U * correctionRatio U (b * baseRank U) / 4

theorem blocks_of_records (disc : DiscreteComparison) (riemann : RiemannBound)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hb : 1 < b) (hε : 0 < ε)
    (he : ε < 1 / 2) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ ε / 8)
    (hs : GoodScales U b ε) (hmid : Medium U b δ)
    (hr : ∃ B : Set ℝ, Rich B (ε * (b - 1) * baseRank U / 1280) ∧
      ∀ x ∈ B, InWindow U b x ∧ RecordEstimate U ε δ x) : LocalBlocks U b ε := by
  obtain ⟨B,hr,hgood⟩ := hr
  obtain ⟨hM,hN,hlarge,hq,hsmall,hsize⟩ := hs
  have hwidth : ∀ x, InWindow U b x → ε * baseRank U *
      correctionRatio U (b * baseRank U) / 4 ≤ upper U ε x - lower U ε x := by
    intro x hx
    have h := window_lo hb hU hx
    have h' := (base_pos hU).trans_le h
    have hq' := ratio_anti hU hM h' hx.2
    rw [width_eq, show ε * baseRank U * correctionRatio U (b * baseRank U) / 4 =
      ε / 4 * (baseRank U * correctionRatio U (b * baseRank U)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h hq'
      (ratio_pos hU hM (h'.trans_le hx.2)).le h'.le) (by positivity)
  apply pack hd hU hM hε he hr
  · exact fun x hx => (base_pos hU).trans_le (window_lo hb hU (hgood x hx).1)
  · exact fun x hx => window_lower hb hU hM hε (hgood x hx).1 hsmall
  · intro x hx
    have h := (base_pos hU).trans_le (window_lo hb hU (hgood x hx).1)
    exact le_trans (sub_le_self _ (mul_nonneg (by linarith : 0 ≤ 1 - 3 * ε / 4)
      (mul_pos h (ratio_pos hU hM h)).le)) (hgood x hx).1.2
  · exact fun x hx => (ratio_anti hU hM (base_pos hU) (window_lo hb hU (hgood x hx).1)).trans hq
  · exact fun x hx => hsize.trans (hwidth x (hgood x hx).1)
  · exact fun x hx => hwidth x (hgood x hx).1
  intro x hx j hj hj'
  exact local_of_record disc riemann hd hU hM hN hlarge hε he hδ hδ' hmid
    ((base_pos hU).trans_le (window_lo hb hU (hgood x hx).1)) (hgood x hx).1.2 (hgood x hx).2
    ((window_lower hb hU hM hε (hgood x hx).1 hsmall).trans hj) hj hj'


theorem width_scale (hU : IsFiniteVolOpen U) (hb : 1 < b) (ε : ℝ) :
    ε * baseRank U * correctionRatio U (b * baseRank U) / 4 =
    ε * weylConst 0 d * surfaceCoeff d 0 / (4 * Real.sqrt (b ^ ((2 : ℝ) / d))) *
    sizeAtOne U := by
  have hb' : 0 < b := by linarith
  have hv := hU.vol_pos
  have hw := weylConst_pos (σ := 0) le_rfl d
  unfold correctionRatio predict baseRank
  rw [mul_div_cancel_right₀ b (mul_pos hw hv).ne']
  field_simp

variable {V : ℕ → Set (Euc d)}

theorem good_scales (hU : ∀ i, IsFiniteVolOpen (V i)) (hb : 1 < b) (hε : 0 < ε)
    (hM : Tendsto (fun i => sizeAtOne (V i)) atTop atTop)
    (hR : Tendsto (fun i => sizeAtOne (V i) / vol (V i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, GoodScales (V i) b ε := by
  have hr : Tendsto (fun i => correctionRatio (V i) (baseRank (V i))) atTop (𝓝 0) := by
    have h := hR.const_mul (surfaceCoeff d 0)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with i
    unfold correctionRatio
    rw [pred_one (hU i), Real.sqrt_one, mul_one, mul_div_assoc]
  have hb' : 0 < b := by linarith
  have hc : 0 < ε * weylConst 0 d * surfaceCoeff d 0 /
      (4 * Real.sqrt (b ^ ((2 : ℝ) / d))) :=
    div_pos (mul_pos (mul_pos hε (weylConst_pos le_rfl _)) (coeff_pos le_rfl)) (by positivity)
  have hw : Tendsto (fun i => ε * baseRank (V i) *
      correctionRatio (V i) (b * baseRank (V i)) / 4) atTop atTop :=
    (hM.const_mul_atTop hc).congr' (Eventually.of_forall fun i => (width_scale (hU i) hb ε).symm)
  have hw0 := weylConst_pos (σ := 0) le_rfl d
  filter_upwards [hM.eventually (eventually_gt_atTop (1 / weylConst 0 d)),
    hR.eventually (gt_mem_nhds zero_lt_one), eventually_large hε hM,
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hr.eventually (gt_mem_nhds (show 0 < (b - 1) / (8 * b) from
      div_pos (sub_pos.mpr hb) (by positivity))), hw.eventually (eventually_ge_atTop 16)]
    with i hm hv hl hq hr' ht
  have hm' : 0 < sizeAtOne (V i) := lt_trans (by positivity) hm
  have hv' : sizeAtOne (V i) < vol (V i) := (div_lt_one (hU i).vol_pos).mp hv
  have hn : 1 < baseRank (V i) := by
    unfold baseRank
    rw [mul_comm]
    exact (div_lt_iff₀ hw0).mp (lt_trans hm hv')
  exact ⟨hm', hn, hl, le_of_lt hq, le_of_lt hr', ht⟩



end LocalRanks


end Drum
end
