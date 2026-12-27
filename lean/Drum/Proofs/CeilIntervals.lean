-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-- A sufficiently long interval contains at least half its length in integers. -/
theorem interval_mass (lo hi : ℝ) (hl : 0 ≤ lo) (hw : 2 ≤ hi - lo) :
    (hi - lo) / 2 ≤ ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).card : ℝ) ∧
    (∀ j ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊, lo ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi) := by
  have hhi : 0 ≤ hi := by linarith
  have hceil : (⌈lo⌉₊ : ℝ) < lo + 1 := Nat.ceil_lt_add_one hl
  have hfloor : hi < (⌊hi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one hi
  have hle_real : (⌈lo⌉₊ : ℝ) ≤ (⌊hi⌋₊ : ℝ) := by linarith
  have hle : ⌈lo⌉₊ ≤ ⌊hi⌋₊ + 1 := Nat.le_succ_of_le (Nat.cast_le.mp hle_real)
  constructor
  · rw [Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    linarith
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 : (⌈lo⌉₊ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
    have h2 : (j : ℝ) ≤ (⌊hi⌋₊ : ℝ) := Nat.cast_le.mpr hj.2
    exact ⟨(Nat.le_ceil lo).trans h1, h2.trans (Nat.floor_le hhi)⟩

/-- A bounded family of subintervals of sufficient length has a disjoint
block decomposition with the same union. -/
theorem decompose_blocks (lo hi w m : ℝ) (good : ℕ → Prop) (s : Finset ℕ)
    (hsize : m ≤ s.card)
    (hgood : ∀ j ∈ s, lo ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi ∧ good j)
    (hwide : ∀ j ∈ s, ∃ a b : ℕ, j ∈ Finset.Icc a b ∧
        Finset.Icc a b ⊆ s ∧ w ≤ (Finset.Icc a b).card) :
    Blocks lo hi w m good := by
  let cls : ℕ → Finset ℕ := fun j =>
    s.filter fun k => Finset.Icc (min j k) (max j k) ⊆ s
  have hcls_mem : ∀ j k, k ∈ cls j ↔ k ∈ s ∧ Finset.Icc (min j k) (max j k) ⊆ s := by
    intro j k
    simp only [cls, Finset.mem_filter]
  have hcls_sub : ∀ j, cls j ⊆ s := fun j => Finset.filter_subset _ s
  have hcls_self : ∀ j ∈ s, j ∈ cls j := by
    intro j hj
    refine (hcls_mem j j).mpr ⟨hj, fun x hx => ?_⟩
    rw [min_self, max_self, Finset.mem_Icc] at hx
    rwa [le_antisymm hx.2 hx.1]
  have hbridge : ∀ a b c : ℕ,
      Finset.Icc (min a b) (max a b) ⊆ s →
      Finset.Icc (min b c) (max b c) ⊆ s →
      Finset.Icc (min a c) (max a c) ⊆ s := by
    intro a b c hab hbc x hx
    rw [Finset.mem_Icc] at hx
    rcases le_total x b with hxb | hbx
    · rcases min_le_iff.mp hx.1 with hax | hcx
      · exact hab (Finset.mem_Icc.mpr
          ⟨le_trans (min_le_left a b) hax, le_trans hxb (le_max_right a b)⟩)
      · exact hbc (Finset.mem_Icc.mpr
          ⟨le_trans (min_le_right b c) hcx, le_trans hxb (le_max_left b c)⟩)
    · rcases le_max_iff.mp hx.2 with hxa | hxc
      · exact hab (Finset.mem_Icc.mpr
          ⟨le_trans (min_le_right a b) hbx, le_trans hxa (le_max_left a b)⟩)
      · exact hbc (Finset.mem_Icc.mpr
          ⟨le_trans (min_le_left b c) hbx, le_trans hxc (le_max_right b c)⟩)
  have hcls_eq : ∀ i j k : ℕ, k ∈ cls i → k ∈ cls j → cls i = cls j := by
    intro i j k hki hkj
    have hik : Finset.Icc (min i k) (max i k) ⊆ s := ((hcls_mem i k).mp hki).2
    have hjk : Finset.Icc (min j k) (max j k) ⊆ s := ((hcls_mem j k).mp hkj).2
    have hkj' : Finset.Icc (min k j) (max k j) ⊆ s := by rwa [min_comm, max_comm]
    have hij : Finset.Icc (min i j) (max i j) ⊆ s := hbridge i k j hik hkj'
    have hji : Finset.Icc (min j i) (max j i) ⊆ s := by rwa [min_comm, max_comm]
    ext x
    simp only [hcls_mem]
    exact ⟨fun hx => ⟨hx.1, hbridge j i x hji hx.2⟩,
      fun hx => ⟨hx.1, hbridge i j x hij hx.2⟩⟩
  refine ⟨s.image cls, ?_, ?_, ?_⟩
  · intro block hblock
    rw [Finset.mem_image] at hblock
    rcases hblock with ⟨j, hj, rfl⟩
    have hj_mem : j ∈ cls j := hcls_self j hj
    have hne : (cls j).Nonempty := ⟨j, hj_mem⟩
    let a := (cls j).min' hne
    let b := (cls j).max' hne
    have ha_mem : a ∈ cls j := (cls j).min'_mem hne
    have hb_mem : b ∈ cls j := (cls j).max'_mem hne
    have hab_le : a ≤ b := (cls j).min'_le b hb_mem
    have haj_sub : Finset.Icc (min a j) (max a j) ⊆ s := by
      have hja : Finset.Icc (min j a) (max j a) ⊆ s := ((hcls_mem j a).mp ha_mem).2
      rwa [min_comm, max_comm]
    have hjb_sub : Finset.Icc (min j b) (max j b) ⊆ s := ((hcls_mem j b).mp hb_mem).2
    have hab_sub : Finset.Icc a b ⊆ s := by
      have h := hbridge a j b haj_sub hjb_sub
      rwa [min_eq_left hab_le, max_eq_right hab_le] at h
    have hcls_eq_Icc : cls j = Finset.Icc a b := by
      ext k
      constructor
      · intro hk
        exact Finset.mem_Icc.mpr ⟨(cls j).min'_le k hk, (cls j).le_max' k hk⟩
      · intro hk
        have hk' := Finset.mem_Icc.mp hk
        have haj_le : a ≤ j := (cls j).min'_le j hj_mem
        have hjb_le : j ≤ b := (cls j).le_max' j hj_mem
        refine (hcls_mem j k).mpr ⟨hab_sub hk, fun x hx => hab_sub ?_⟩
        rw [Finset.mem_Icc] at hx ⊢
        exact ⟨(le_min haj_le hk'.1).trans hx.1, hx.2.trans (max_le hjb_le hk'.2)⟩
    have hw_cls : w ≤ ((cls j).card : ℝ) := by
      rcases hwide j hj with ⟨u, v, hj_uv, huv_sub, huv_card⟩
      have hj_uv' := Finset.mem_Icc.mp hj_uv
      have huv_cls : Finset.Icc u v ⊆ cls j := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        refine (hcls_mem j k).mpr ⟨huv_sub hk, fun x hx => huv_sub ?_⟩
        rw [Finset.mem_Icc] at hx ⊢
        exact ⟨(le_min hj_uv'.1 hk'.1).trans hx.1, hx.2.trans (max_le hj_uv'.2 hk'.2)⟩
      have hcard : ((Finset.Icc u v).card : ℝ) ≤ ((cls j).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card huv_cls)
      exact huv_card.trans hcard
    refine ⟨a, b, hab_le, hcls_eq_Icc, (hgood a (hcls_sub j ha_mem)).1,
      (hgood b (hcls_sub j hb_mem)).2.1, hw_cls, fun k hk => (hgood k (hcls_sub j hk)).2.2⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨i, _, rfl⟩
    rcases ht₂ with ⟨j, _, rfl⟩
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact hne (hcls_eq i j k hki hkj)
  · have hunion : (s.image cls).biUnion id = s := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨j, _, rfl⟩, hk⟩
        exact hcls_sub j hk
      · intro hk
        exact ⟨cls k, ⟨k, hk, rfl⟩, hcls_self k hk⟩
    rw [hunion]
    exact hsize

end Drum
end
