-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransversePair

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n N : ℕ} {S : Sample n N}

def Sampling (S : Sample n N) (K : Set (Euc n)) : Prop :=
  ∀ G : Euc n → ℝ, Continuous G → HasCompactSupport G → tsupport G ⊆ K →
    S.sum (spectrum G) ≤ ∫ y, G y ^ 2

theorem sample_sq (S : Sample n N) (G : Euc n → ℝ) :
    (∑ j, (∫ y, G y * S.row y j) ^ 2) = S.sum (spectrum G) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sample.row, Fin.append_left, Fin.append_right, realMode, imagMode]
  simp_rw [mul_left_comm (G _) (√(S.weight j)), integral_const_mul]
  rw [mul_pow, mul_pow, Real.sq_sqrt (S.nonneg _)]
  unfold spectrum; ring

theorem synth_integral (F : Frame n m) (h : Modes F) (x : Vec m)
    (G : Euc n → ℝ) (hc : Continuous G) (hs : HasCompactSupport G) :
    (∫ y, G y * synth F x y) = ∑ j, x j * ∫ y, G y * F.row y j := by
  unfold synth
  simp_rw [Finset.mul_sum, mul_left_comm (G _) (x _)]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  exact fun i _ => (compact_mul hs hc (h.smooth i).continuous).const_mul _

theorem Sample.Accurate.contract {δ : ℝ} (h : S.Accurate δ)
    {χ : Euc n → ℝ} (hc : Smooth χ) (hk : HasCompactSupport χ)
    (hb : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hs : Sampling S (tsupport χ)) : Contract h.frame χ := by
  intro x
  let v := synth h.frame x
  let G := fun y => χ y ^ 2 * v y
  have hv : Continuous v := (h.modes.synth_smooth x).continuous
  have hG : Continuous G := (hc.continuous.pow 2).mul hv
  have hsub : tsupport G ⊆ tsupport χ := by
    apply closure_mono
    intro y hy
    exact fun he => hy (by simp [G, show χ y = 0 from he])
  have hK : HasCompactSupport G :=
    (show IsCompact (tsupport χ) from hk).of_isClosed_subset (isClosed_tsupport _) hsub
  have hg2 := compact_mul hK hG hG
  have hg := compact_mul hK hG hv
  have hs' := hs G hG hK hsub
  have hle : (∫ y, G y ^ 2) ≤ (∫ y, G y * v y) := by
    simp_rw [pow_two]
    apply integral_mono hg2 hg
    intro y
    obtain ⟨h0,h1⟩ := hb y
    have he : χ y ^ 2 ≤ 1 := by nlinarith
    have hh := mul_le_of_le_one_left (show 0 ≤ χ y ^ 2 * v y ^ 2 by positivity) he
    unfold G; linarith only [hh]
  have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun j => ∫ y, G y * S.row y j)
  rw [sample_sq] at hp
  have he : (∫ y, G y * v y) = ∑ j, x j * (∫ y, G y * S.row y j) :=
    synth_integral h.frame h.modes x G hG hK
  rw [← he] at hp
  have hh := hp.trans (mul_le_mul_of_nonneg_left (hs'.trans hle) (len2_nonneg x))
  have hmain : (∫ y, G y * v y) ≤ len2 x := by
    by_contra! hlt
    have hpos := (len2_nonneg x).trans_lt hlt
    exact (mul_lt_mul_of_pos_right hlt hpos).not_ge (by simpa [pow_two, len2] using hh)
  refine le_trans (le_of_eq ?_) hmain
  apply integral_congr_ae
  filter_upwards with y
  change (χ y * v y) ^ 2 = χ y ^ 2 * v y * v y
  ring

def SamplingInput : Prop :=
  ∀ (n : ℕ) (K : Set (Euc n)), IsCompact K → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (S : Sample n N), S.Accurate δ ∧ Sampling S K

theorem modes_of_sampling (hs : SamplingInput) : ModeInput := by
  intro n χ hc hk hb δ hδ
  obtain ⟨N,S,hS,hs'⟩ := hs n (tsupport χ) hk δ hδ
  exact ⟨_,hS.frame,hS.modes,hS.contract hc hk hb hs',hS.plus,hS.minus⟩

theorem fourier_of_sampling (hs : SamplingInput) : TransverseFourierInput :=
  fourier_of_modes (modes_of_sampling hs)

end Transverse
end Drum
end
