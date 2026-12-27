-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseSpectrum

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {K : Set (Euc n)} {G : Euc n → ℝ}

theorem support_l2 (hK : IsCompact K) (hG : Continuous G) (hc : HasCompactSupport G)
    (hs : tsupport G ⊆ K) :
    (∫ x, |G x|) ^ 2 ≤ volume.real K * ∫ x, G x ^ 2 := by
  have hh : Integrable (fun x => G x ^ 2) :=
    (show Continuous (fun x => G x ^ 2) from hG.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num))
  have h1 : MemLp (fun _ => (1 : ℝ)) 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  have h2 : MemLp (fun x => |G x|) 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq hG.abs.aestronglyMeasurable).mpr
    simp only [sq_abs]
    exact hh.integrableOn
  have ht := integral_cauchy h1 h2 (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => abs_nonneg _)
  simp only [one_mul, one_pow, sq_abs, setIntegral_const, smul_eq_mul, mul_one] at ht
  rw [support_integral hK.measurableSet (fun x hx => hs (subset_tsupport G
      (fun he => hx (by rw [he, abs_zero])))),
    support_integral hK.measurableSet (fun x hx => hs (subset_tsupport G
      (fun he => hx (by rw [he]; norm_num))))] at ht
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) ht 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem phase_osc (hG : Continuous G) (hc : HasCompactSupport G) {R : ℝ} (_hR : 0 ≤ R)
    (hs : ∀ x ∈ tsupport G, ‖x‖ ≤ R) (p q : Euc n) (F : ℝ → ℝ)
    (hF : Continuous F) (h1 : ∀ x, |F x| ≤ 1) (h2 : ∀ x y, |F x - F y| ≤ |x - y|) :
    |(∫ y, G y * F (coordPhase p y)) ^ 2 - (∫ y, G y * F (coordPhase q y)) ^ 2| ≤
      2 * R * dist p q * (∫ y, |G y|) ^ 2 := by
  let a := fun p => ∫ y, G y * F (coordPhase p y)
  let L := ∫ y, |G y|
  have hi (p : Euc n) : Integrable (fun y => G y * F (coordPhase p y)) :=
    compact_mul hc hG (hF.comp (phase_smooth p).continuous)
  have hg : Integrable (fun y => |G y|) := (hG.integrable_of_hasCompactSupport hc).abs
  have hp (p : Euc n) : |a p| ≤ L :=
    abs_integral_le_integral_abs.trans (integral_mono (hi p).abs hg fun y => by
      dsimp; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (h1 _))
  have hd : |a p - a q| ≤ R * dist p q * L := by
    unfold a L
    rw [← integral_sub (hi p) (hi q), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hi p).sub (hi q)).abs (hg.const_mul _) ?_)
    intro y
    simp only [← mul_sub, abs_mul]
    by_cases hy : G y = 0
    · simp [hy]
    rw [mul_comm (R * dist p q)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (h2 _ _).trans ?_
    rw [coordPhase, coordPhase, ← inner_sub_left, dist_eq_norm, mul_comm R]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (hs _ (subset_tsupport G hy)) (norm_nonneg _))
  change |a p ^ 2 - a q ^ 2| ≤ 2 * R * dist p q * L ^ 2
  rw [sq_sub_sq, abs_mul]
  have ha : |a p + a q| ≤ 2 * L := (abs_add_le _ _).trans (by linarith [hp p, hp q])
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  exact (mul_le_mul ha hd (by positivity) (by positivity)).trans_eq (by ring)

theorem spectrum_osc (hK : IsCompact K) {R : ℝ} (hR : 0 ≤ R)
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (hG : Continuous G) (hc : HasCompactSupport G)
    (hs : tsupport G ⊆ K) (p q : Euc n) :
    |spectrum G p - spectrum G q| ≤
      4 * R * volume.real K * dist p q * (∫ x, G x ^ 2) := by
  have he := phase_osc hG hc hR (fun x hx => hKR x (hs hx)) p q
  have hh := (he cos Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le)
  have hi := (he sin Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le)
  unfold spectrum
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  linarith only [hh, hi, mul_le_mul_of_nonneg_left (support_l2 hK hG hc hs)
    (show 0 ≤ 4 * R * dist p q by positivity)]

end Transverse
end Drum
end
