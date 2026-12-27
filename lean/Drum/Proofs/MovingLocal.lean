-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingEnlarge

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A2 geometric reduction. The variables s and n give the offset and
inward direction of the local one-dimensional profile. The level law is
an assertion about volume in normal coordinates, independent of paths. -/

structure Coordinates (d : ℕ) where
  s : ℕ → Euc d → ℝ
  n : ℕ → Euc d → Euc d
  unit : ∀ i x, ‖n i x‖ = 1
  ν : ℕ → Measure (Euc d)
  normal : ∀ i, NormalLaw (ν i)

def band (C : Coordinates d) (i : ℕ) (a b : Euc d → ℝ) : Set (Euc d) :=
  {x | a (C.n i x) < C.s i x ∧ C.s i x ≤ b (C.n i x)}

def TubeLaw (m : ℕ → ℝ) (C : Coordinates d) : Prop :=
  ∀ a b : Euc d → ℝ, Continuous a → Continuous b →
  (∀ᶠ i in atTop, volume (band C i a b) < ⊤) ∧
  Tendsto (fun i => vol (band C i a b) / m i -
    ∫ n, max (b n - a n) 0 ∂C.ν i) atTop (𝓝 0)

def Fits (U : ℕ → Set (Euc d)) (C : Coordinates d) (Φ : ℝ → ℝ) (R ε : ℝ)
    (i : ℕ) (x : Euc d) : Prop :=
  (x ∈ U i ↔ 0 < C.s i x) ∧
    ∀ z : Euc d, ‖z‖ ≤ R →
      |gaussianAverage (U i) 1 (x+z) - Φ (C.s i x + ⟪z, C.n i x⟫)| < ε

def LocalFlat (U : ℕ → Set (Euc d)) (C : Coordinates d) (Φ : ℝ → ℝ) : Prop :=
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ A : ℕ → Set (Euc d),
      (∀ᶠ i in atTop, volume (A i) < ⊤) ∧ Limit (scale U) (fun i => vol (A i)) 0 ∧
      ∀ i x, x ∉ A i → Fits U C Φ R ε i x

def LocalModels (d : ℕ) : Prop :=
  ∃ Φ : ℝ → ℝ, Continuous Φ ∧ StrictMono Φ ∧ Φ 0 = 1/2 ∧
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    ∃ C : Coordinates d, LocalFlat U C Φ ∧ TubeLaw (scale U) C

variable {U : ℕ → Set (Euc d)} {C : Coordinates d} {m : ℕ → ℝ}

theorem small_subset (hm : ∀ᶠ i in atTop, 0 < m i) {A B : ℕ → Set (Euc d)}
    (h : Limit m (fun i => vol (B i)) 0) (he : ∀ᶠ i in atTop, volume (B i) < ⊤)
    (hs : ∀ i, A i ⊆ B i) : Limit m (fun i => vol (A i)) 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hm] with i hi using div_nonneg ENNReal.toReal_nonneg hi.le
  · filter_upwards [hm, he] with i hi h' using
      div_le_div_of_nonneg_right (measureReal_mono (hs i) h'.ne) hi.le

theorem exists_pos_small {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (h0 : Φ 0 = 1/2)
    {τ : ℝ} (hτ : 0 < τ) : ∃ δ : ℝ, 0 < δ ∧ Φ δ < 1/2 + τ := by
  have H : Tendsto Φ (𝓝[>] 0) (𝓝 (1/2)) := h0 ▸ hΦ.continuousWithinAt
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (H.eventually (gt_mem_nhds (lt_add_of_pos_right _ hτ)))).exists

theorem models_good (h : LocalModels d) : GoodVolume d := by
  intro τ hτ _
  -- The depth must precede the sequence. For that reason the profile
  -- function in the input is common to the dimension.
  obtain ⟨Φ,hΦ,hmono,h0,h⟩ := h
  obtain ⟨δ,hδ,hδ'⟩ := exists_pos_small hΦ h0 hτ
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro L hL U hU hf
  obtain ⟨C,hl,_⟩ := h U hU hf
  let ε := min (1/2 + τ - Φ δ) (Φ (δ/2) - 1/2)
  have hε : 0 < ε := lt_min (sub_pos.mpr hδ')
    (sub_pos.mpr (h0 ▸ hmono (half_pos hδ)))
  obtain ⟨A,ha,ha',hfit⟩ := hl L ε (by linarith) hε
  refine small_subset (scale_pos hf) ha' ha ?_
  intro i x hx
  by_contra hn
  have h1 := (hfit i x hn).2 0 (by simp; linarith)
  simp only [add_zero, inner_zero_left] at h1
  have hx' : δ < C.s i x := by
    by_contra! hle
    linarith [(abs_lt.mp h1).2, hx.1, hmono.monotone hle,
      show ε ≤ 1/2 + τ - Φ δ from min_le_left _ _]
  refine hx.2 ⟨C.n i x, C.unit i x, ?_⟩
  rintro y ⟨hy,hy'⟩
  change -(δ/2) < ⟪y-x,C.n i x⟫ at hy'
  have h2 := (hfit i x hn).2 (y-x) (by
    rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le)
  rw [add_sub_cancel] at h2
  change 1/2 + 0 < gaussianAverage (U i) 1 y
  linarith [(abs_lt.mp h2).1, show ε ≤ Φ (δ/2) - 1/2 from min_le_right _ _,
    hmono (show δ/2 < C.s i x + ⟪y-x,C.n i x⟫ by linarith)]

theorem tube_constant (ht : TubeLaw m C) (a b : ℝ) (hab : a ≤ b) :
    (∀ᶠ i in atTop, volume (band C i (fun _ => a) (fun _ => b)) < ⊤) ∧
      Limit m (fun i => vol (band C i (fun _ => a) (fun _ => b))) (b-a) := by
  obtain ⟨hf,hl⟩ := ht (fun _ => a) (fun _ => b) continuous_const continuous_const
  have he (i : ℕ) : (∫ _ : Euc d, max (b-a) 0 ∂C.ν i) = b-a := by
    let := (C.normal i).1
    simp [max_eq_left (sub_nonneg.mpr hab)]
  simp_rw [he] at hl
  exact ⟨hf, by unfold Limit; simpa using hl.add_const (b-a)⟩

end Moving
end Drum
end
