-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingSweep
public import Drum.Proofs.MovingObstacle

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A2 and A6. Use superlevel sets of the actual Gaussian average.
A slowly decreasing threshold works for every path law at once. -/

def smoothSet (U : Set (Euc d)) (a : ℝ) : Set (Euc d) :=
  {x | 1/2 + a < gaussianAverage U 1 x}

def SmoothedProfiles (d : ℕ) : Prop :=
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    ∀ a : ℕ → ℝ, (∀ i, 0 ≤ a i) → Tendsto a atTop (𝓝 0) →
    let O := fun i => smoothSet (U i) (a i)
    SweepProfile (scale U) O ∧ Close (scale U) O U

def CompactCracks (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ τ : ℝ, 0 < τ → τ < 1/2 → IsCompact (cracks U 1 τ)

def Enlargements (d : ℕ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1/2 → ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 1 < L →
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
  ∃ S : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (S i)) ∧
    (∀ i, U i ⊆ S i) ∧ (∀ i, smoothSet (U i) 0 ⊆ S i) ∧
    Limit (scale U) (fun i => vol (S i \ U i)) 0 ∧
    ∀ i, TruncatedHalfSpace (S i) (cracks (U i) 1 τ) L δ

variable {U S : ℕ → Set (Euc d)} {τ δ L : ℝ}

def threshold (n : ℕ) : ℝ := (1/((n:ℝ)+1))/4

theorem threshold_pos (n : ℕ) : 0 < threshold n := by unfold threshold; positivity
theorem threshold_lt (n : ℕ) : threshold n < 1/2 := by
  unfold threshold
  rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem diagonal (hf : Flat U) (h : SmallCracks U) :
    ∃ a : ℕ → ℝ, (∀ i, 0 < a i ∧ a i < 1/2) ∧ Tendsto a atTop (𝓝 0) ∧
      Limit (scale U) (fun i => crackCost (U i) 1 (a i)) 0 := by
  have he (n : ℕ) : ∀ᶠ i in atTop,
      crackCost (U i) 1 (threshold n) / scale U i < threshold n :=
    (h _ (threshold_pos n) (threshold_lt n)).eventually (gt_mem_nhds (threshold_pos n))
  choose N hN using fun n => eventually_atTop.mp (he n)
  let k (i : ℕ) := Nat.findGreatest (fun n => N n ≤ i) i
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro n
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (N n)] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  have ht : Tendsto threshold atTop (𝓝 0) := by
    unfold threshold
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)
  refine ⟨fun i => threshold (k i), fun _ => ⟨threshold_pos _, threshold_lt _⟩, ht.comp hk, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hk) ?_ ?_
  · filter_upwards [scale_pos hf] with i hi using div_nonneg (cap_nonneg _ _) hi.le
  · filter_upwards [eventually_ge_atTop (N 0)] with i hi
    exact (hN (k i) i (Nat.findGreatest_spec (P := fun n => N n ≤ i) (Nat.zero_le i) hi)).le

theorem cap_empty : cap 1 (∅ : Set (Euc d)) = 0 := by
  refine le_antisymm ?_ (cap_nonneg _ _)
  refine (cap_le (testFunctions (Set.univ : Set (Euc d))).zero_mem isOpen_empty
    (Subset.refl _) (by simp)).trans ?_
  simp [mass, energy, gradSq, pd]

theorem close_superset (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U)
    (hS : ∀ i, IsFiniteVolOpen (S i)) (_h1 : ∀ i, U i ⊆ S i)
    (h2 : ∀ i, smoothSet (U i) 0 ⊆ S i) (hv : Limit (scale U) (fun i => vol (S i \ U i)) 0)
    (ho : Close (scale U) (fun i => smoothSet (U i) 0) U) :
    Close (scale U) (fun i => smoothSet (U i) 0) S := by
  constructor
  · unfold Limit
    simp_rw [fun i => Set.sdiff_eq_empty.mpr (h2 i)]
    simp [vol]
  · have H := hv.add ho.2
    rw [add_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
    · filter_upwards [scale_pos hf] with i hi using div_nonneg ENNReal.toReal_nonneg hi.le
    · filter_upwards [scale_pos hf] with i hi
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hi.le
      have hs : S i \ smoothSet (U i) 0 ⊆ (S i \ U i) ∪ (U i \ smoothSet (U i) 0) := by
        intro x hx
        by_cases h : x ∈ U i
        · exact Or.inr ⟨h,hx.2⟩
        · exact Or.inl ⟨hx.1,h⟩
      exact (measureReal_mono hs (measure_union_lt_top (finite_part sdiff_subset (hS i).2.2)
        (finite_part sdiff_subset (hU i).2.2)).ne).trans (measureReal_union_le _ _)

theorem enlarged_direct (hp : SmoothedProfiles d) (hl : PathLaws d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U)
    (hS : ∀ i, IsFiniteVolOpen (S i)) (h1 : ∀ i, U i ⊆ S i)
    (h2 : ∀ i, smoothSet (U i) 0 ⊆ S i) (hv : Limit (scale U) (fun i => vol (S i \ U i)) 0)
    (q : Heat) (hq : q ≠ .resolvent) (t : ℝ) (ht : 0 < t) :
    Limit (scale U) (fun i => q.value (S i) t) (q.coeff t) := by
  obtain ⟨P⟩ := hl q hq t ht
  obtain ⟨hop, hop'⟩ := hp U hU hf (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
  exact heat_from_sweep P hop (scale_pos hf) hS (close_superset hU hf hS h1 h2 hv hop') h2

theorem vol_difference (hU : ∀ i, IsFiniteVolOpen (U i))
    (hS : ∀ i, IsFiniteVolOpen (S i)) (h1 : ∀ i, U i ⊆ S i)
    (hv : Limit (scale U) (fun i => vol (S i \ U i)) 0) :
    Limit (scale U) (fun i => vol (S i) - vol (U i)) 0 := by
  have he (i : ℕ) : vol (S i \ U i) = vol (S i) - vol (U i) :=
    measureReal_sdiff (h1 i) (hU i).1.measurableSet (hS i).2.2.ne
  simp_rw [he] at hv
  exact hv

theorem cracks_subset {A B : Set (Euc d)} (hδ : 0 < δ) (hL : 1 < L)
    (hh : TruncatedHalfSpace B (cracks A 1 τ) L δ) : cracks A 1 τ ⊆ B \ A := by
  intro x hx
  obtain ⟨n, _, hn⟩ := hh x hx
  exact ⟨hn ⟨Metric.mem_ball_self (by linarith), by simpa using hδ⟩, hx.1⟩

end Moving
end Drum
end
