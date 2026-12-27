-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsBasis
public import Drum.Proofs.CeilIntervals

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

variable {η : ℝ}

theorem bounds (hN : 0 < N) (he : 0 ≤ η) (hu : η ≤ 1/64)
    (hx : x ∈ Icc (9*N/8) (16*N)) :
    N ≤ (1-2*η)*x ∧ (1-η)*x ≤ 16*N := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  constructor
  · nlinarith [hx.1, mul_le_mul_of_nonneg_right hu hx0]
  · nlinarith [hx.2, mul_nonneg he hx0]

/-- Assign the level at x to the floor of (1-η)x. The short interval of levels
covered by each integer costs at most 80/N in Lebesgue measure. -/
theorem level_blocks
    (hN : 0 < N) (he : 0 ≤ η) (hu : η ≤ 1/64) (hw : 2 ≤ N*η)
    (good : ℕ → Prop) (f : ℝ → ℝ) (b : ℝ)
    (levels : ∀ z ∈ Ioo (b-1/25) b, ∃ x ∈ Icc (9*N/8) (16*N),
      (∀ y ∈ Icc N x, f y ≤ z ∧ z ≤ f y + 64/N * (x-y)) ∧
      (∀ j : ℕ, (j : ℝ) ∈ Icc ((1-2*η)*x) ((1-η)*x) → good j)) :
    Blocks N (16*N) (N*η/2) (N/3200) good := by
  let valid (x : ℝ) := x ∈ Icc (9*N/8) (16*N) ∧
    ∀ j : ℕ, (j : ℝ) ∈ Icc ((1-2*η)*x) ((1-η)*x) → good j
  let s := (Finset.Icc ⌈N⌉₊ ⌊16*N⌋₊).filter fun j : ℕ =>
    ∃ x, valid x ∧ (j : ℝ) ∈ Icc ((1-2*η)*x) ((1-η)*x)
  have mem (j : ℕ) (x : ℝ) (hv : valid x)
      (hj : (j : ℝ) ∈ Icc ((1-2*η)*x) ((1-η)*x)) : j ∈ s := by
    have hb := bounds hN he hu hv.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr (hb.1.trans hj.1), Nat.le_floor (hj.2.trans hb.2)⟩, x, hv, hj⟩
  refine decompose_blocks _ _ _ _ _ s ?_ ?_ ?_
  · let J (j : ℕ) := Icc (f (j/(1-η))) (f (j/(1-η)) + 80/N)
    have cover : Ioo (b-1/25) b ⊆ ⋃ j ∈ s, J j := by
      intro z hz
      obtain ⟨x,hx,hf,hg⟩ := levels z hz
      have hb := bounds hN he hu hx
      have hp : 0 < 1-η := by linarith
      have hx0 : N ≤ x := by linarith [hx.1]
      have hwide := hw.trans (mul_le_mul_of_nonneg_right hx0 he)
      let j := ⌊(1-η)*x⌋₊
      have hj : (j : ℝ) ≤ (1-η)*x := Nat.floor_le (mul_nonneg hp.le (hN.le.trans hx0))
      have hj' : (1-η)*x < (j : ℝ)+1 := Nat.lt_floor_add_one _
      have hjl : (1-2*η)*x ≤ (j : ℝ) := by linarith
      have hjs := mem j x ⟨hx,hg⟩ ⟨hjl,hj⟩
      refine mem_iUnion₂.mpr ⟨j,hjs,?_⟩
      have hyl : N ≤ (j : ℝ)/(1-η) := (le_div_iff₀ hp).mpr (by
        nlinarith [hb.1, mul_nonneg hN.le he])
      have hyu : (j : ℝ)/(1-η) ≤ x := (div_le_iff₀ hp).mpr (by linarith)
      have hxy : x - (j : ℝ)/(1-η) ≤ 5/4 := by
        rw [sub_le_comm, le_div_iff₀ hp]
        linarith
      have hh := hf _ ⟨hyl,hyu⟩
      refine ⟨hh.1, hh.2.trans (add_le_add le_rfl ?_)⟩
      exact (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (64:ℝ)/N)).trans
        (by apply le_of_eq; ring)
    have hmeas := (measure_mono (μ := volume) cover).trans (measure_biUnion_finset_le s J)
    have hJ (j : ℕ) : volume (J j) = ENNReal.ofReal (80/N) := by
      simp [J, Real.volume_Icc]
    simp only [Real.volume_Ioo, sub_sub_cancel, hJ, Finset.sum_const, nsmul_eq_mul] at hmeas
    have hr := ENNReal.toReal_mono (by finiteness) hmeas
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/25), ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity : 0 ≤ 80/N)] at hr
    field_simp at hr
    linarith
  · intro j hj
    obtain ⟨x,hv,hj'⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hl,hr⟩ := bounds hN he hu hv.1
    exact ⟨hl.trans hj'.1, hj'.2.trans hr, hv.2 j hj'⟩
  · intro j hj
    obtain ⟨x,hv,hj'⟩ := (Finset.mem_filter.mp hj).2
    have hb := bounds hN he hu hv.1
    have hlen : N*η ≤ (1-η)*x - (1-2*η)*x := by
      have : N ≤ x := by linarith [hv.1.1]
      nlinarith [mul_le_mul_of_nonneg_right this he]
    obtain ⟨hc,hall⟩ := interval_mass _ _ (hN.le.trans hb.1) (hw.trans hlen)
    refine ⟨_, _, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hj'.1, Nat.le_floor hj'.2⟩, ?_, ?_⟩
    · exact fun k hk => mem k x hv (hall k hk)
    · exact le_trans (by gcongr) hc

end Records
end Drum
end
