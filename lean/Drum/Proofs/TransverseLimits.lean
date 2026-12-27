-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseApprox

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n N : ℕ} {B K : Set (Euc n)} {A : Euc n → ℝ} {e r b : ℝ}

def Sample.shrink (S : Sample n N) (hr : 0 < r) : Sample n N where
  p := S.p
  weight := fun j => S.weight j / (1 + r)
  mem := S.mem
  nonneg := fun j => div_nonneg (S.nonneg j) (by positivity)

theorem Sample.shrink_sum (S : Sample n N) (hr : 0 < r) (f : Euc n → ℝ) :
    (S.shrink hr).sum f = S.sum f / (1 + r) := by
  unfold Sample.sum Sample.shrink
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by dsimp; ring

/-- The estimates we use from integration over the frequency ball. -/
structure UpperMoment (B : Set (Euc n)) (A : Euc n → ℝ) (b : ℝ) : Prop where
  base : (∫ p in B, A p ∂angular n) ≤ b
  dir : ∀ g, (∫ p in B, directional A g p ∂angular n) ≤ (‖g‖ / √n) ^ 2 * b

theorem upper_limit (hB : IsCompact B) (hin : B ⊆ Metric.ball 0 1) (hn : 1 ≤ n) (hA : ContinuousOn A B)
    (hb : 0 < b) (hr : 0 < r) (h : UpperMoment B A b) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {N : ℕ} (S : Sample n N), AccurateOn (angular n) B η S →
      (S.shrink hr).upper A b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  filter_upwards [approx_cont hB hA (mul_pos hr hb),
    approx_directions hB hin hA (show 0 < r * b / n by positivity)] with η h1 h2
  intro N S hS
  constructor
  · rw [Sample.shrink_sum, div_le_iff₀ (by positivity)]
    linarith only [h.base, (abs_le.mp (h1 S hS)).2]
  · intro g
    change (S.shrink hr).sum (directional A g) ≤ _
    rw [Sample.shrink_sum, div_le_iff₀ (by positivity)]
    have hd := h.dir g
    rw [div_pow, Real.sq_sqrt hn'.le] at hd ⊢
    have ht := (abs_le.mp (h2 S hS g)).2
    rw [show r * b / (n : ℝ) * ‖g‖ ^ 2 = ‖g‖ ^ 2 / (n : ℝ) * b * r by ring] at ht
    linarith only [hd, ht]

structure Band (B : Set (Euc n)) (δ : ℝ) : Prop where
  compact : IsCompact B
  inside : B ⊆ Metric.ball 0 1
  plus : weylConst (1/2) n - δ ≤ ∫ p in B, height p ∂angular n
  minus : (∫ p in B, 1 / height p ∂angular n) ≤ weylConst (-1/2) n
  h0 : UpperMoment B m0weight (weylConst (-3/4) n)
  h1 : UpperMoment B m1weight (weylConst (-1/4) n)

def BandInput : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ δ : ℝ, 0 < δ → ∃ B : Set (Euc n), Band B δ

theorem height_cont (n : ℕ) : Continuous (height (n := n)) := by
  unfold height; fun_prop

theorem sample_of_band (hK : IsCompact K) (hn : 1 ≤ n) {δ : ℝ} (hd : 0 < δ)
    (h : Band B (δ/3)) : ∃ N, ∃ S : Sample n N, S.Accurate δ ∧ Sampling S K := by
  have hf (p : Euc n) (hp : p ∈ B) : 0 < height p :=
    height_pos (by simpa [Metric.mem_ball] using h.inside hp)
  have hi : ContinuousOn (fun p => 1 / height p) B :=
    continuousOn_const.div (height_cont _).continuousOn (fun p hp => (hf p hp).ne')
  have h0 : ContinuousOn m0weight B :=
    continuousOn_const.div ((height_cont _).mul (height_cont _).sqrt).continuousOn
      (fun p hp => (mul_pos (hf p hp) (Real.sqrt_pos.mpr (hf p hp))).ne')
  have h1 : ContinuousOn m1weight B :=
    continuousOn_const.div (height_cont _).sqrt.continuousOn
      (fun p hp => (Real.sqrt_pos.mpr (hf p hp)).ne')
  have hl := weyl_pos (by norm_num : (-1 : ℝ) < 1/2) n
  have hu := weyl_pos (by norm_num : (-1 : ℝ) < -1/2) n
  let r := δ / 3 / weylConst (1/2) n
  have hr : 0 < r := by unfold r; positivity
  have hr' : r * weylConst (1/2) n = δ / 3 := div_mul_cancel₀ _ hl.ne'
  have he : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ N, ∃ S : Sample n N, S.Accurate δ ∧ Sampling S K := by
    filter_upwards [self_mem_nhdsWithin,
      approx_cont h.compact (height_cont _).continuousOn (show 0 < δ / 3 by positivity),
      approx_cont h.compact hi (mul_pos hr hu),
      upper_limit h.compact h.inside hn h0 (weyl_pos (by norm_num) _) hr h.h0,
      upper_limit h.compact h.inside hn h1 (weyl_pos (by norm_num) _) hr h.h1,
      approx_spectrum h.compact hK hr] with η hη hplus hminus hu0 hu1 hS
    obtain ⟨N,S,hq⟩ := quadrature h.inside h.compact (show 0 < η from hη)
    refine ⟨N,S.shrink hr,⟨?_,?_,hu0 S hq,hu1 S hq⟩,?_⟩
    · rw [Sample.shrink_sum, le_div_iff₀ (by positivity)]
      linarith only [h.plus, (abs_le.mp (hplus S hq)).1, hr', mul_pos hr hd]
    · rw [Sample.shrink_sum, div_le_iff₀ (by positivity)]
      linarith only [h.minus, (abs_le.mp (hminus S hq)).2]
    · intro G hG hc hs
      rw [Sample.shrink_sum, div_le_iff₀ (by positivity), mul_comm _ (1 + r)]
      exact hS S hq G hG hc hs
  exact he.exists.choose_spec

theorem sampling_of_bands (h : BandInput) : SamplingInput := by
  intro n K hK δ hδ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1,singletonSample,sample_zero_dim hδ K⟩
  obtain ⟨B,hB⟩ := h n hn _ (show 0 < δ/3 by positivity)
  exact sample_of_band hK hn hδ hB

theorem fourier_of_bands (h : BandInput) : TransverseFourierInput :=
  fourier_of_sampling (sampling_of_bands h)

end Transverse
end Drum
end
