-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingSlice

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! The local profile is only needed at fixed shifts. Lipschitz continuity
of the one-dimensional profile and uniform continuity of Gaussian averages
allow a finite-net argument. -/

structure Charts (d : ℕ) where
  Φ : ℝ → ℝ
  monotone : StrictMono Φ
  lip : ∀ x y, |Φ x - Φ y| ≤ |x-y|
  half : Φ 0 = 1/2
  frame : (ℕ → Set (Euc d)) → Coordinates d

/-- The geometric A2 task for a single displacement. The signed offset can
be given the sign of the original indicator on the exceptional points. -/
def FixedShift (F : Charts d) : Prop :=
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
  let C := F.frame U
  (∀ i x, x ∈ U i ↔ 0 < C.s i x) ∧
  ∀ z : Euc d, ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → Set (Euc d),
    (∀ᶠ i in atTop, volume (A i) < ⊤) ∧ Limit (scale U) (fun i => vol (A i)) 0 ∧
    ∀ i x, x ∉ A i → |gaussianAverage (U i) 1 (x+z) - F.Φ (C.s i x + ⟪z,C.n i x⟫)| < ε

def Negligible (m : ℕ → ℝ) (A : ℕ → Set (Euc d)) : Prop :=
  (∀ᶠ i in atTop, volume (A i) < ⊤) ∧ Limit m (fun i => vol (A i)) 0

variable {m : ℕ → ℝ}

theorem negligible_union {A B : ℕ → Set (Euc d)} (hm : ∀ᶠ i in atTop, 0 < m i)
    (ha : Negligible m A) (hb : Negligible m B) :
    Negligible m (fun i => A i ∪ B i) := by
  refine ⟨?_,?_⟩
  · filter_upwards [ha.1,hb.1] with i hi hj using measure_union_lt_top hi hj
  · have H := ha.2.add hb.2
    rw [zero_add] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
    · filter_upwards [hm] with i hi using div_nonneg ENNReal.toReal_nonneg hi.le
    · filter_upwards [hm] with i hi
      rw [← add_div]
      exact div_le_div_of_nonneg_right (measureReal_union_le _ _) hi.le

theorem negligible_finite (hm : ∀ᶠ i in atTop, 0 < m i)
    (A : Euc d → ℕ → Set (Euc d)) (h : ∀ z, Negligible m (A z))
    (s : Finset (Euc d)) : Negligible m (fun i => ⋃ z ∈ s, A z i) := by
  induction s using Finset.induction_on with
  | empty => simp [Negligible,Limit,vol]
  | @insert z s hz ih =>
    simp only [Finset.set_biUnion_insert]
    exact negligible_union hm (h z) ih

theorem fixed_to_local {F : Charts d} (h : FixedShift F)
    {U : ℕ → Set (Euc d)} (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) :
    LocalFlat U (F.frame U) F.Φ := by
  intro R ε _ he
  let C := F.frame U
  have he' : 0 < ε/3 := by positivity
  obtain ⟨hr,hs⟩ := h U hU hf
  obtain ⟨r,hr',hg⟩ := gaussian_uniform d he'
  let ρ := min r (ε/3)
  have hρ : 0 < ρ := lt_min hr' he'
  obtain ⟨s,hcov⟩ := (isCompact_closedBall (0:Euc d) R).elim_finite_subcover
    (fun z => Metric.ball z ρ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hρ⟩)
  choose A hA using fun z => hs z _ he'
  have hN := negligible_finite (scale_pos hf) A (fun z => ⟨(hA z).1,(hA z).2.1⟩) s
  refine ⟨_,hN.1,hN.2,?_⟩
  intro i x hx
  refine ⟨hr i x,?_⟩
  intro z hz
  obtain ⟨w,hw,hzw⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ Metric.closedBall (0:Euc d) R by
    simpa using hz))
  have h0 : dist z w < min r (ε/3) := Metric.mem_ball.mp hzw
  have h1 := hg (U i) (x+w) (x+z) (by simpa using (lt_min_iff.mp h0).1)
  have h2 := (hA w).2.2 i x (fun hy => hx (Set.mem_iUnion₂.mpr ⟨w,hw,hy⟩))
  have h3 := F.lip (C.s i x + ⟪z,C.n i x⟫) (C.s i x + ⟪w,C.n i x⟫)
  rw [add_sub_add_left_eq_sub, ← inner_sub_left] at h3
  have h4 := abs_real_inner_le_norm (z-w) (C.n i x)
  rw [C.unit,mul_one,← dist_eq_norm] at h4
  have h5 := h3.trans_lt (h4.trans_lt (lt_min_iff.mp h0).2)
  change |gaussianAverage (U i) 1 (x+w) - F.Φ (C.s i x + ⟪w,C.n i x⟫)| < ε/3 at h2
  change |gaussianAverage (U i) 1 (x+z) - F.Φ (C.s i x + ⟪z,C.n i x⟫)| < ε
  rw [abs_lt] at h1 h2 h5 ⊢
  constructor <;> linarith

theorem chart_models {F : Charts d} (h : FixedShift F)
    (hs : ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
      SliceLaw (scale U) (F.frame U)) : LocalModels d := by
  have hc : Continuous F.Φ := by
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq] using F.lip x y
  exact ⟨F.Φ,hc,F.monotone,F.half,fun U hU hf =>
    ⟨F.frame U,fixed_to_local h hU hf,tube_of_slices (hs U hU hf) (scale_pos hf)⟩⟩

end Moving
end Drum
end
