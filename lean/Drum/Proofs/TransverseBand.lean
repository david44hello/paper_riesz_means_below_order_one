-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseIsotropy

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ}

private theorem angular_ball_finite (n : ℕ) : angular n (ball n) < ⊤ := by
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (angular_finite (isCompact_closedBall (0 : Euc n) 1))

private theorem cutoff_band (hn : 1 ≤ n) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : Set (Euc n), IsCompact B ∧ B ⊆ ball n ∧
      (∀ p q, ‖p‖ = ‖q‖ → (p ∈ B ↔ q ∈ B)) ∧
      weylConst (1/2) n - δ ≤ ∫ p in B, height p ∂angular n := by
  let V := (angular n).real (ball n)
  have hV : 0 ≤ V := measureReal_nonneg
  let r := δ / (1 + V)
  have hr : 0 < r := by unfold r; positivity
  let B := {p : Euc n | r ≤ height p}
  have hc : IsClosed B := isClosed_le continuous_const (height_cont n)
  have hin : B ⊆ ball n := by
    intro p hp
    have he := (Real.sqrt_pos.mp (hr.trans_le hp))
    simp only [ball, Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg p]
  have hB : IsCompact B := (isCompact_closedBall (0 : Euc n) 1).of_isClosed_subset hc
    (hin.trans Metric.ball_subset_closedBall)
  refine ⟨B,hB,hin,?_,?_⟩
  · intro p q hpq
    simp [B, height, hpq]
  have hfin := angular_ball_finite n
  have hi := ball_height hn
  have he := norm_setIntegral_le_of_norm_le_const (f := height) (C := r)
    (μ := angular n) (s := ball n \ B)
    ((measure_mono sdiff_subset).trans_lt hfin) (by
      intro p hp
      have h : height p < r := lt_of_not_ge hp.2
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ height p from Real.sqrt_nonneg _)]
      exact h.le)
  have hb : (angular n).real (ball n \ B) ≤ V :=
    measureReal_mono sdiff_subset hfin.ne
  have hs : r * V ≤ δ := by unfold r; field_simp; linarith
  have hu : (∫ p in B, height p ∂angular n) + (∫ p in ball n \ B, height p ∂angular n) =
      weylConst (1/2) n := by
    rw [← setIntegral_union (show Disjoint B (ball n \ B) from disjoint_left.mpr fun _ h h' => h'.2 h)
      (Metric.isOpen_ball.measurableSet.diff hc.measurableSet) (hi.1.mono_set hin)
      (hi.1.mono_set sdiff_subset), union_sdiff_cancel hin, hi.2]
  rw [Real.norm_eq_abs] at he
  linarith only [hu, (le_abs_self _).trans he, mul_le_mul_of_nonneg_left hb hr.le, hs]

/-- Truncate only the leading coefficient. Positivity bounds the remaining
terms by the corresponding integrals on the full frequency ball. -/
theorem bands : BandInput := by
  intro n hn δ hd
  obtain ⟨B,hc,hin,hs,hh⟩ := cutoff_band hn hd
  have ht := height_cont n
  have hf (p : Euc n) (hp : p ∈ B) : 0 < height p := Real.sqrt_pos.mpr (ball_height_pos (hin hp))
  have hi := ball_inv hn
  refine ⟨B, hc, hin, hh, ?_, ?_, ?_⟩
  · exact (setIntegral_mono_set hi.1 (Eventually.of_forall (fun p => by
      show 0 ≤ 1 / height p; unfold height; positivity)) (Eventually.of_forall hin)).trans_eq hi.2
  · have hm := ball_m0 hn
    exact angular_upper hn hc hin hs (fun p q he => by simp [m0weight, height, he])
      (fun p => by unfold m0weight height; positivity)
      (continuousOn_const.div (ht.mul ht.sqrt).continuousOn
        fun p hp => (mul_pos (hf p hp) (Real.sqrt_pos.mpr (hf p hp))).ne') hm.1 hm.2
  · have hm := ball_m1 hn
    exact angular_upper hn hc hin hs (fun p q he => by simp [m1weight, height, he])
      (fun p => by unfold m1weight height; positivity)
      (continuousOn_const.div ht.sqrt.continuousOn
        fun p hp => (Real.sqrt_pos.mpr (hf p hp)).ne') hm.1 hm.2

end Transverse
end Drum
end
