-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Take limits of spectral weights against functions vanishing at infinity.
module

public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

open Filter
open scoped Topology

namespace HeatDomain

/-- A uniform bound on the error from truncating a weighted series.
The proof also establishes summability of the weighted series. -/
private theorem spectral_weighted_bounds
    {u v : ℕ → ℝ} {C δ : ℝ}
    (hu : ∀ k, 0 ≤ u k)
    (huC : ∀ F : Finset ℕ, (∑ k ∈ F, u k) ≤ C)
    (hv : ∀ k, 0 ≤ v k)
    (s : Finset ℕ)
    (hδ : 0 ≤ δ)
    (htail : ∀ k ∉ s, v k ≤ δ) :
    (∑ k ∈ s, u k * v k) ≤ (∑' k, u k * v k) ∧
    (∑' k, u k * v k) ≤ (∑ k ∈ s, u k * v k) + C * δ := by
  have h0 (k : ℕ) : 0 ≤ u k * v k :=
    mul_nonneg (hu k) (hv k)

  have hF (F : Finset ℕ) :
      (∑ k ∈ F, u k * v k) ≤
        (∑ k ∈ s, u k * v k) + C * δ := by
    rw [← Finset.sum_inter_add_sum_sdiff F s]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        Finset.inter_subset_right (fun k _ _ => h0 k)
    · calc
        (∑ k ∈ F \ s, u k * v k)
            ≤ ∑ k ∈ F \ s, u k * δ :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left
              (htail k (Finset.mem_sdiff.mp hk).2) (hu k)
        _ = (∑ k ∈ F \ s, u k) * δ := by
          rw [Finset.sum_mul]
        _ ≤ C * δ :=
          mul_le_mul_of_nonneg_right (huC (F \ s)) hδ

  have hs : Summable (fun k => u k * v k) :=
    summable_of_sum_le
      (c := (∑ k ∈ s, u k * v k) + C * δ) h0 hF

  exact ⟨hs.sum_le_tsum s (fun k _ => h0 k),
    hs.tsum_le_of_sum_le hF⟩

/-- Extract nonnegative spectral weights of bounded total mass.
The same subsequence works for every pointwise convergent family
of nonnegative tests with a common vanishing envelope. -/
theorem exists_spectral_weights
    (w : ℕ → ℕ → ℝ) {C : ℝ}
    (hw : ∀ n k, 0 ≤ w n k)
    (hmass : ∀ n, ∃ a ≤ C, HasSum (w n) a) :
    ∃ (N : ℕ → ℕ) (W : ℕ → ℝ),
      StrictMono N ∧
      (∀ k, Tendsto (fun n => w (N n) k) atTop (𝓝 (W k))) ∧
      (∀ k, 0 ≤ W k) ∧
      Summable W ∧
      (∑' k, W k) ≤ C ∧
      ∀ (g : ℕ → ℕ → ℝ) (G b : ℕ → ℝ),
        (∀ k, Tendsto (fun n => g n k) atTop (𝓝 (G k))) →
        (∀ n k, 0 ≤ g n k ∧ g n k ≤ b k) →
        Tendsto b atTop (𝓝 0) →
        Tendsto (fun n => ∑' k, w (N n) k * g (N n) k)
          atTop (𝓝 (∑' k, W k * G k)) := by
  -- Every finite sum of original weights is bounded by C.
  have hfin (n : ℕ) (F : Finset ℕ) :
      (∑ k ∈ F, w n k) ≤ C := by
    obtain ⟨a, ha, hs⟩ := hmass n
    exact ((hs.summable.sum_le_tsum F
      (fun k _ => hw n k)).trans_eq hs.tsum_eq).trans ha

  have hwC (n k : ℕ) : w n k ≤ C := by
    simpa only [Finset.sum_singleton] using hfin n {k}

  have hC : 0 ≤ C := (hw 0 0).trans (hwC 0 0)

  -- Compactness of the countable product of closed intervals.
  let x : ℕ → ℕ → Set.Icc (0 : ℝ) C :=
    fun n k => ⟨w n k, hw n k, hwC n k⟩

  have hcompact :
      IsCompact (Set.univ : Set (ℕ → Set.Icc (0 : ℝ) C)) :=
    isCompact_univ

  obtain ⟨y, _, N, hN, hxy⟩ :=
    hcompact.tendsto_subseq (x := x)
      (fun _ => Set.mem_univ _)

  let W : ℕ → ℝ := fun k => (y k).val

  have hlim (k : ℕ) :
      Tendsto (fun n => w (N n) k) atTop (𝓝 (W k)) := by
    have hk := tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hxy k)
    exact hk

  have hW (k : ℕ) : 0 ≤ W k :=
    (y k).property.1

  -- Pass each finite mass bound through the coordinatewise limit.
  have hWfin (F : Finset ℕ) :
      (∑ k ∈ F, W k) ≤ C := by
    have hl :
        Tendsto (fun n => ∑ k ∈ F, w (N n) k)
          atTop (𝓝 (∑ k ∈ F, W k)) :=
      tendsto_finsetSum F (fun k _ => hlim k)
    exact le_of_tendsto' hl (fun n => hfin (N n) F)

  have hWs : Summable W :=
    summable_of_sum_le (c := C) hW hWfin

  have hWC : (∑' k, W k) ≤ C :=
    hWs.tsum_le_of_sum_le hWfin

  refine ⟨N, W, hN, hlim, hW, hWs, hWC, ?_⟩

  intro g G b hg hgb hb

  -- The limiting test obeys the same envelope.
  have hG (k : ℕ) : 0 ≤ G k ∧ G k ≤ b k :=
    ⟨ge_of_tendsto' (hg k) (fun n => (hgb n k).1),
      le_of_tendsto' (hg k) (fun n => (hgb n k).2)⟩

  refine Metric.tendsto_atTop.mpr fun ε hε => ?_

  -- Choose a tail tolerance that also works when C = 0.
  have hCp : 0 < C + 1 := by linarith
  let δ : ℝ := (ε / 2) / (C + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hCp

  have hsmall : C * δ < ε / 2 := by
    calc
      C * δ < (C + 1) * δ :=
        mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε / 2 :=
        (mul_comm (C + 1) δ).trans
          (div_mul_cancel₀ _ hCp.ne')

  obtain ⟨K, hK⟩ :=
    ((tendsto_order.mp hb).2 δ hδ).exists_forall_of_atTop

  let s := Finset.range K

  have htail (k : ℕ) (hk : k ∉ s) : b k ≤ δ := by
    have hk' : K ≤ k :=
      not_lt.mp fun h => hk (Finset.mem_range.mpr h)
    exact (hK k hk').le

  -- The finite heads converge along the extracted subsequence.
  have hhead :
      Tendsto (fun n => ∑ k ∈ s, w (N n) k * g (N n) k)
        atTop (𝓝 (∑ k ∈ s, W k * G k)) := by
    refine tendsto_finsetSum s fun k _ => ?_
    exact (hlim k).mul ((hg k).comp hN.tendsto_atTop)

  obtain ⟨M, hM⟩ :=
    (Metric.tendsto_atTop.mp hhead) (ε / 2) (half_pos hε)

  refine ⟨M, fun n hn => ?_⟩

  -- Both infinite sums lie between their finite heads and
  -- their finite heads plus the same error C * δ.
  obtain ⟨hnLo, hnHi⟩ :=
    spectral_weighted_bounds
      (u := w (N n)) (v := g (N n))
      (hw (N n)) (hfin (N n))
      (fun k => (hgb (N n) k).1) s hδ.le
      (fun k hk => (hgb (N n) k).2.trans (htail k hk))

  obtain ⟨hWLo, hWHi⟩ :=
    spectral_weighted_bounds
      (u := W) (v := G)
      hW hWfin (fun k => (hG k).1) s hδ.le
      (fun k hk => (hG k).2.trans (htail k hk))

  have hm := hM n hn
  rw [Real.dist_eq, abs_lt] at hm ⊢
  constructor
  · linarith only [hm.1, hnLo, hWHi, hsmall]
  · linarith only [hm.2, hnHi, hWLo, hsmall]

end HeatDomain
