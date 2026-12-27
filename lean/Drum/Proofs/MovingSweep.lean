-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingCore

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A3. Ranges may be sampled at countably many dense times, in any order.
Comparisons here use no smoothness of boundaries. -/

def hits (Z A : Set (Euc d)) := {x | ∃ z ∈ Z, x + z ∈ A}
def exited (A Z : Set (Euc d)) := A ∩ hits Z Aᶜ
def swept (A Z : Set (Euc d)) := vol (exited A Z)

variable {A B K Z : Set (Euc d)}

theorem finite_part {A B : Set (Euc d)} (h : A ⊆ B) (hf : volume B < ⊤) :
    volume A < ⊤ := (measure_mono h).trans_lt hf

theorem hit_compact (hZ : IsCompact Z) (hK : IsCompact K) : IsCompact (hits Z K) := by
  have h : hits Z K = (fun p : Euc d × Euc d => p.1 - p.2) '' (K ×ˢ Z) := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨(x+z,z), ⟨hx,hz⟩, add_sub_cancel_right _ _⟩
    · rintro ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
      exact ⟨z, hz, by simpa using hy⟩
  rw [h]
  exact (hK.prod hZ).image (by fun_prop)

theorem grid_subset (ω : Path d) (n : ℕ) : points ω (some n) ⊆ points ω none := by
  rintro _ ⟨j,rfl⟩
  exact subset_closure (Set.mem_range_self _)

theorem grid_hits (ω : Path d) (n : ℕ) (hA : volume A < ⊤) :
    volume (hits (points ω (some n)) A) < ⊤ ∧
      vol (hits (points ω (some n)) A) ≤ ((n:ℝ)+1) * vol A := by
  have he : hits (points ω (some n)) A =
      ⋃ j : Fin (n+1), (fun x => x + ω j) ⁻¹' A := by
    ext x
    simp [hits, points]
  rw [he]
  constructor
  · refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun j _ => by rw [measure_preimage_add_right]; exact hA)
  · unfold vol
    refine (measureReal_iUnion_fintype_le (μ := volume)
      (fun j : Fin (n+1) => (fun x => x + ω j) ⁻¹' A)).trans_eq ?_
    simp [Measure.real, measure_preimage_add_right]

theorem swept_compare {Z' : Set (Euc d)} (hz : Z ⊆ Z') (hab : volume A < ⊤)
    (hb : volume B < ⊤) (hk : volume (hits Z K) < ⊤) (h : B \ A ⊆ K) :
    swept A Z ≤ swept B Z' + vol (A \ B) + vol (hits Z K) := by
  have hsub : exited A Z ⊆ (exited B Z' ∪ (A \ B)) ∪ hits Z K := by
    rintro x ⟨hx, z, hZ, hxz⟩
    by_cases hxB : x ∈ B
    · by_cases hy : x + z ∈ B
      · exact Or.inr ⟨z, hZ, h ⟨hy, hxz⟩⟩
      · exact Or.inl (Or.inl ⟨hxB,z,hz hZ,hy⟩)
    · exact Or.inl (Or.inr ⟨hx,hxB⟩)
  have hf : volume ((exited B Z' ∪ (A \ B)) ∪ hits Z K) < ⊤ := by
    apply measure_union_lt_top _ hk
    exact measure_union_lt_top (finite_part inter_subset_left hb) (finite_part sdiff_subset hab)
  refine (measureReal_mono hsub hf.ne).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (measureReal_union_le _ _) le_rfl

theorem grid_compare (ω : Path d) (n : ℕ) (ha : volume A < ⊤) (hb : volume B < ⊤) :
    swept A (points ω (some n)) ≤ swept B (points ω none) +
      vol (A \ B) + ((n:ℝ)+1) * vol (B \ A) := by
  obtain ⟨hg, h⟩ := grid_hits ω n (finite_part sdiff_subset hb (A := B \ A))
  exact (swept_compare (grid_subset ω n) ha hb hg (Subset.refl _)).trans
    (add_le_add le_rfl h)

def NormalLaw (ν : Measure (Euc d)) : Prop := IsProbabilityMeasure ν ∧ ∀ᵐ n ∂ν, ‖n‖ = 1

def meanWidth (ν : Measure (Euc d)) (Z : Set (Euc d)) : ℝ :=
  ∫ n, width Z n ∂ν

def Sample (Z : Set (Euc d)) : Prop := FullRange Z ∨ (Z.Finite ∧ 0 ∈ Z)

/-- The uniform estimate is required only for the full connected ranges. -/
def SweepProfile (m : ℕ → ℝ) (O : ℕ → Set (Euc d)) : Prop :=
  (∀ i, IsOpen (O i) ∧ volume (O i) < ⊤) ∧
  ∃ ν : ℕ → Measure (Euc d), (∀ i, NormalLaw (ν i)) ∧
    (∀ Z : Set (Euc d), Sample Z →
      Tendsto (fun i => swept (O i) Z / m i - meanWidth (ν i) Z) atTop (𝓝 0)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ Z : Set (Euc d), FullRange Z →
      |swept (O i) Z / m i| ≤ C * (1 + radius Z)^d

/-- Path identities obtained from the motion and bridge laws. The full path is represented by the closure of
dense samples. No estimate for hitting a compact obstacle is assumed. -/
structure PathData (d : ℕ) (q : Heat) (t : ℝ) where
  μ : Measure (Path d)
  prob : IsProbabilityMeasure μ
  paths : ∀ᵐ ω ∂μ, FullRange (points ω none) ∧ ω 0 = 0
  moments : Integrable (fun ω => (1 + radius (points ω none))^d + radius (points ω none)) μ
  means : Option ℕ → ℝ
  full : means none = q.coeff t
  grids : Tendsto (fun n => means (some n)) atTop (𝓝 (q.coeff t))
  reflection : ∀ k : Option ℕ, ∀ ν : Measure (Euc d), NormalLaw ν →
    Integrable (fun ω => meanWidth ν (points ω k)) μ ∧
    (∫ ω, meanWidth ν (points ω k) ∂μ) = means k
  measurable : ∀ k : Option ℕ, ∀ A : Set (Euc d), IsOpen A → volume A < ⊤ →
    Integrable (fun ω => swept A (points ω k)) μ
  killing : ∀ A : Set (Euc d), IsFiniteVolOpen A →
    (∫ ω, swept A (points ω none) ∂μ) = q.value A t

def PathLaws (d : ℕ) : Prop :=
  ∀ q : Heat, q ≠ .resolvent → ∀ t : ℝ, 0 < t → Nonempty (PathData d q t)


variable {q : Heat} {t : ℝ} {m : ℕ → ℝ} {O Y : ℕ → Set (Euc d)}

def Close (m : ℕ → ℝ) (A B : ℕ → Set (Euc d)) :=
  Limit m (fun i => vol (A i \ B i)) 0 ∧ Limit m (fun i => vol (B i \ A i)) 0

theorem radius_bound (hz : IsCompact Z) : 0 ≤ radius Z ∧ ∀ z ∈ Z, ‖z‖ ≤ radius Z := by
  have hb : BddAbove (insert 0 ((fun z => ‖z‖) '' Z)) :=
    ((hz.image continuous_norm).insert 0).bddAbove
  exact ⟨le_csSup hb (Set.mem_insert _ _),
    fun z h => le_csSup hb (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ h))⟩

theorem width_bound (hz : IsCompact Z) (ha : A ⊆ Z) {n : Euc d} (hn : ‖n‖ = 1) :
    0 ≤ width A n ∧ width A n ≤ radius Z := by
  have hb : ∀ y ∈ insert 0 ((fun z => -⟪z,n⟫) '' A), y ≤ radius Z := by
    rintro y (rfl|⟨z,hz',rfl⟩)
    · exact (radius_bound hz).1
    · have h := abs_real_inner_le_norm z n
      rw [hn, mul_one] at h
      exact (neg_le_abs _).trans (h.trans ((radius_bound hz).2 z (ha hz')))
  exact ⟨le_csSup ⟨_,hb⟩ (Set.mem_insert _ _), csSup_le (Set.insert_nonempty _ _) hb⟩

theorem meanWidth_bound (hz : IsCompact Z) (ha : A ⊆ Z) {ν : Measure (Euc d)}
    (hν : NormalLaw ν) : |meanWidth ν A| ≤ radius Z := by
  let := hν.1
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (radius Z)) ?_).trans_eq (by simp)
  filter_upwards [hν.2] with n hn
  obtain ⟨h1,h2⟩ := width_bound hz ha hn
  rwa [Real.norm_eq_abs, abs_of_nonneg h1]

theorem grid_domination (hz : FullRange Z) (ha : A ⊆ Z) (ho : volume B < ⊤)
    {ν : Measure (Euc d)} (hν : NormalLaw ν) {u c : ℝ} (hc : 0 < c)
    (h : |swept B Z / u| ≤ c * (1 + radius Z)^d) :
    |swept B A / u - meanWidth ν A| ≤ (c+1) * ((1 + radius Z)^d + radius Z) := by
  have hsub : exited B A ⊆ exited B Z := by
    rintro x ⟨hx,z,hz',hx'⟩
    exact ⟨hx,z,ha hz',hx'⟩
  have hle : swept B A ≤ swept B Z :=
    measureReal_mono hsub (finite_part inter_subset_left ho).ne
  have h' : |swept B A / u| ≤ |swept B Z / u| := by
    rw [abs_div, abs_div, abs_of_nonneg (show 0 ≤ swept B A from measureReal_nonneg),
      abs_of_nonneg (show 0 ≤ swept B Z from measureReal_nonneg)]
    exact div_le_div_of_nonneg_right hle (abs_nonneg _)
  have hr := (radius_bound hz.1).1
  refine (abs_sub _ _).trans ((add_le_add (h'.trans h) (meanWidth_bound hz.1 ha hν)).trans ?_)
  nlinarith [show 0 ≤ (1 + radius Z)^d by positivity]

theorem sweep_average (P : PathData d q t) (k : Option ℕ) (h : SweepProfile m O) :
    Limit m (fun i => ∫ ω, swept (O i) (points ω k) ∂P.μ) (P.means k) := by
  obtain ⟨hO, ν, hν, hl, C, hcp, hC⟩ := h
  have hc : ∀ᵐ ω ∂P.μ, Sample (points ω k) := by
    filter_upwards [P.paths] with ω hw
    cases k with
    | none => exact Or.inl hw.1
    | some n => exact Or.inr ⟨Set.finite_range _, ⟨⟨0, by omega⟩,hw.2⟩⟩
  let F (i : ℕ) (ω : Path d) := swept (O i) (points ω k) / m i - meanWidth (ν i) (points ω k)
  have hi (i : ℕ) := (P.measurable k (O i) (hO i).1 (hO i).2).div_const (m i)
  have hj (i : ℕ) := P.reflection k (ν i) (hν i)
  have hd : Tendsto (fun i => ∫ ω, F i ω ∂P.μ) atTop (𝓝 (∫ _ : Path d, (0:ℝ) ∂P.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (C+1) * ((1 + radius (points ω none))^d + radius (points ω none)))
      (Eventually.of_forall fun i => ((hi i).sub (hj i).1).aestronglyMeasurable)
      ?_ (P.moments.const_mul _) ?_
    · filter_upwards [hC] with i hci
      filter_upwards [P.paths] with ω hw
      rw [Real.norm_eq_abs]
      exact grid_domination hw.1 (by cases k with
        | none => exact Subset.refl _
        | some n => exact grid_subset ω n) (hO i).2 (hν i) hcp (hci _ hw.1)
    · filter_upwards [hc] with ω hw using hl _ hw
  have he (i : ℕ) : (∫ ω, F i ω ∂P.μ) =
      (∫ ω, swept (O i) (points ω k) ∂P.μ) / m i - P.means k := by
    unfold F
    rw [integral_sub (hi i) (hj i).1, integral_div, (hj i).2]
  simp_rw [he, integral_zero] at hd
  unfold Limit
  simpa using hd.add_const (P.means k)

theorem lower_from_grids (P : PathData d q t) (h : SweepProfile m O)
    (hm : ∀ᶠ i in atTop, 0 < m i) (hY : ∀ i, IsFiniteVolOpen (Y i)) (hv : Close m O Y)
    {a : ℝ} (ha : a < q.coeff t) : ∀ᶠ i in atTop, a < q.value (Y i) t / m i := by
  let := P.prob
  obtain ⟨n, hn⟩ := (P.grids.eventually (lt_mem_nhds ha)).exists
  have ht := ((sweep_average P (some n) h).sub hv.1).sub (hv.2.const_mul ((n:ℝ)+1))
  rw [mul_zero, sub_zero, sub_zero] at ht
  filter_upwards [hm, ht.eventually (lt_mem_nhds hn)] with i hi hl
  have hb := integral_mono (P.measurable (some n) _ (h.1 i).1 (h.1 i).2)
    (((P.measurable none _ (hY i).1 (hY i).2.2).add
      (integrable_const (vol (O i \ Y i)))).add (integrable_const (((n:ℝ)+1) * vol (Y i \ O i))))
    (fun ω => grid_compare ω n (h.1 i).2 (hY i).2.2)
  rw [integral_add' ((P.measurable none _ (hY i).1 (hY i).2.2).add (integrable_const _))
    (integrable_const _), integral_add' (P.measurable none _ (hY i).1 (hY i).2.2)
    (integrable_const _), P.killing _ (hY i)] at hb
  simp only [integral_const, probReal_univ, one_smul] at hb
  have hh := div_le_div_of_nonneg_right hb hi.le
  rw [add_div, add_div, mul_div_assoc] at hh
  exact lt_of_lt_of_le hl (by linarith)

theorem heat_from_sweep (P : PathData d q t) (h : SweepProfile m O)
    (hm : ∀ᶠ i in atTop, 0 < m i) (hY : ∀ i, IsFiniteVolOpen (Y i)) (hv : Close m O Y)
    (hsub : ∀ i, O i ⊆ Y i) :
    Limit m (fun i => q.value (Y i) t) (q.coeff t) := by
  let := P.prob
  refine tendsto_order.2 ⟨fun _ => lower_from_grids P h hm hY hv, ?_⟩
  intro b hb
  have ht := (sweep_average P none h).add hv.2
  rw [P.full, add_zero] at ht
  filter_upwards [hm, ht.eventually (gt_mem_nhds hb)] with i hi hu
  have hO := P.measurable none _ (h.1 i).1 (h.1 i).2
  have hj : ∀ Z, swept (Y i) Z ≤ swept (O i) Z + vol (Y i \ O i) := by
    intro Z
    have hh := swept_compare (Z := Z) (K := ∅) (Subset.refl _) (hY i).2.2 (h.1 i).2
      (by simp [hits]) (by simp [(Set.sdiff_eq_empty.mpr (hsub i))])
    simpa [hits,vol] using hh
  have h0 := integral_mono (P.measurable none _ (hY i).1 (hY i).2.2)
    (hO.add (integrable_const (vol (Y i \ O i)))) (fun _ => hj _)
  rw [integral_add' hO (integrable_const _), P.killing _ (hY i),
    integral_const, probReal_univ, one_smul] at h0
  rw [← add_div] at hu
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right h0 hi.le) hu

end Moving
end Drum
end
