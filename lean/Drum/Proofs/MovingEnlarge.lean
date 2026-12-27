-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingUniform

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A6. Passing from a small exceptional volume to an open comparison domain.
Cover one fixed ball by translates of a smaller one. No selection of centers
depending on the index is needed. -/

def halo (A : Set (Euc d)) (r : ℝ) := ⋃ x ∈ A, Metric.ball x r

theorem halo_open (A : Set (Euc d)) (r : ℝ) : IsOpen (halo A r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem halo_volume (d : ℕ) {r : ℝ} (hr : 0 < r) (L : ℝ) :
    ∃ N : ℕ, ∀ A : Set (Euc d), volume (halo A r) < ⊤ →
      volume (halo A L) < ⊤ ∧ vol (halo A L) ≤ (N:ℝ) * vol (halo A r) := by
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0:Euc d) L).elim_finite_subcover
    (fun z => Metric.ball z r) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨s.card, ?_⟩
  intro A h
  let f (z : Euc d) := translateSet (halo A r) z
  have hf : volume (⋃ z ∈ s, f z) < ⊤ := by
    refine (measure_biUnion_finset_le s f).trans_lt (ENNReal.sum_lt_top.mpr ?_)
    intro z hz
    change volume ((fun x => x - z) ⁻¹' halo A r) < ⊤
    simp only [sub_eq_add_neg, measure_preimage_add_right, h]
  have hsub : halo A L ⊆ ⋃ z ∈ s, f z := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp hy
    have hxy : y - x ∈ Metric.closedBall (0:Euc d) L := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hs hxy)
    refine Set.mem_iUnion₂.mpr ⟨z,hz,?_⟩
    change y-z ∈ halo A r
    refine Set.mem_iUnion₂.mpr ⟨x,hx,?_⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, ← dist_eq_norm]
    exact Metric.mem_ball.mp hz'
  refine ⟨finite_part hsub hf, (measureReal_mono hsub hf.ne).trans
    ((measureReal_biUnion_finset_le s f).trans_eq ?_)⟩
  change ∑ z ∈ s, vol (translateSet (halo A r) z) = _
  simp [vol_translateSet]

def Good (A : Set (Euc d)) (L δ : ℝ) (x : Euc d) : Prop :=
  ∃ n : Euc d, ‖n‖ = 1 ∧ Metric.ball x L ∩ {y | -δ < ⟪y - x,n⟫} ⊆ A

def bad (U : Set (Euc d)) (τ L δ : ℝ) : Set (Euc d) :=
  {x | 1/2 + τ ≤ gaussianAverage U 1 x ∧ ¬ Good (smoothSet U 0) L δ x}

theorem bad_finite (U : Set (Euc d)) (hU : IsFiniteVolOpen U) {τ : ℝ} (hτ : 0 < τ) (L δ : ℝ) :
    volume (bad U τ L δ) < ⊤ :=
  finite_part (fun _ hx => hx.1)
    (compact_level hU (show 0 < 1/2 + τ by linarith)).measure_lt_top

theorem good_move {O : Set (Euc d)} {L δ : ℝ} {x y : Euc d}
    (h1 : dist y x < L) (h2 : dist y x < δ/2) (h : Good O (2*L) δ y) :
    Good O L (δ/2) x := by
  obtain ⟨n,hn,hs⟩ := h
  refine ⟨n,hn,?_⟩
  rintro z ⟨hz,he⟩
  apply hs
  constructor
  · rw [Metric.mem_ball] at hz ⊢
    rw [dist_comm y] at h1
    linarith [dist_triangle z x y]
  · change -(δ/2) < ⟪z-x,n⟫ at he
    change -δ < ⟪z-y,n⟫
    have hi := (le_abs_self _).trans (abs_real_inner_le_norm (y-x) n)
    rw [hn, mul_one, ← dist_eq_norm] at hi
    rw [show z-y = (z-x)-(y-x) by abel, inner_sub_left]
    linarith

/-- A2 input for enlargement. Only a volume bound on the exceptional Gaussian
centers is needed. There is no control of capacity on these centers. -/
def GoodVolume (d : ℕ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1/2 → ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 1 < L →
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    Limit (scale U) (fun i => vol (bad (U i) τ L δ)) 0

theorem enlargements (hd : 1 ≤ d) (hg : GoodVolume d) (hp : SmoothedProfiles d) : Enlargements d := by
  intro τ hτ hτ'
  obtain ⟨δ,hδ,hg'⟩ := hg (τ/2) (by linarith) (by linarith)
  refine ⟨δ/2, by linarith, ?_⟩
  intro L hL U hU hf
  obtain ⟨r,hr,hu⟩ := gaussian_uniform d (half_pos hτ)
  let R := min r (min L (δ/2))
  have hR : 0 < R := lt_min hr (lt_min (by linarith) (half_pos hδ))
  obtain ⟨N,hN⟩ := halo_volume d hR L
  let A i := bad (U i) τ L (δ/2)
  let B i := bad (U i) (τ/2) (2*L) δ
  let O i := smoothSet (U i) 0
  let S i := (U i ∪ O i) ∪ halo (A i) L
  have hsub (i : ℕ) : halo (A i) R ⊆ B i := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp hy
    have hdist : dist y x < R := Metric.mem_ball.mp hy
    obtain ⟨h1,h2,h3⟩ : dist y x < r ∧ dist y x < L ∧ dist y x < δ/2 := by
      simpa only [R,lt_min_iff] using hdist
    refine ⟨?_,fun hh => hx.2 (good_move h2 h3 hh)⟩
    linarith [hx.1, (abs_lt.mp (hu (U i) x y h1)).2]
  have hB (i : ℕ) : volume (B i) < ⊤ := bad_finite _ (hU i) (half_pos hτ) _ _
  have hA (i : ℕ) := hN (A i) (finite_part (hsub i) (hB i))
  have hO (i : ℕ) : volume (O i) < ⊤ := finite_smoothSet (hU i) le_rfl
  have hs (i : ℕ) : U i ⊆ S i := fun _ hx => Or.inl (Or.inl hx)
  have hs' (i : ℕ) : O i ⊆ S i := fun _ hx => Or.inl (Or.inr hx)
  refine ⟨S, ?_, hs, hs', ?_, ?_⟩
  · intro i
    exact ⟨((hU i).1.union (open_smoothSet (hU i) 0)).union (halo_open _ _),
      (hU i).2.1.trans_le (measure_mono (hs i)),
      measure_union_lt_top (measure_union_lt_top (hU i).2.2 (hO i)) (hA i).1⟩
  · have h0 := (hp U hU hf (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds).2.1
    have h1 := hg' (2*L) (by linarith) U hU hf
    have H := h0.add (h1.const_mul (N:ℝ))
    rw [mul_zero, add_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
    · filter_upwards [scale_pos hf] with i hi using div_nonneg ENNReal.toReal_nonneg hi.le
    · filter_upwards [scale_pos hf] with i hi
      rw [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hi.le
      have hi' : S i \ U i ⊆ (O i \ U i) ∪ halo (A i) L := by
        rintro x ⟨(hx|hx)|hx,hu'⟩
        · exact (hu' hx).elim
        · exact Or.inl ⟨hx,hu'⟩
        · exact Or.inr hx
      refine (measureReal_mono hi' (measure_union_lt_top (finite_part sdiff_subset (hO i))
        (hA i).1).ne).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
      exact (hA i).2.trans (mul_le_mul_of_nonneg_left (measureReal_mono (hsub i) (hB i).ne)
        (Nat.cast_nonneg N))
  · intro i x hx
    by_cases h : Good (O i) L (δ/2) x
    · obtain ⟨n,hn,hn'⟩ := h
      exact ⟨n,hn,hn'.trans (hs' i)⟩
    · refine ⟨EuclideanSpace.single ⟨0,hd⟩ 1, by simp, ?_⟩
      exact fun _ hy => Or.inr (Set.mem_iUnion₂.mpr ⟨x,⟨hx.2,h⟩,hy.1⟩)

end Moving
end Drum
end
