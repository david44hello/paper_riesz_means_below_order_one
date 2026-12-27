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

variable {n : ℕ}

private theorem beta01 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (t - 1)) =
      Gamma s * Gamma t / Gamma (s + t) := by
  have h := Complex.betaIntegral_scaled (s : ℂ) (t : ℂ) zero_lt_one
  rw [Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ)
    (by simpa using hs) (by simpa using ht)] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have he : (∫ x in (0 : ℝ)..1, ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((s : ℂ) - 1) * ((1 : ℂ) - x) ^ ((t : ℂ) - 1) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_sub, Complex.ofReal_one]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [he, h, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.ofReal_add, ← Complex.Gamma_ofReal]

def radial (a r : ℝ) := if r < 1 then (1 - r ^ 2) ^ a else 0
def ball (n : ℕ) := Metric.ball (0 : Euc n) 1
def weight (a : ℝ) (p : Euc n) := (1 - ‖p‖ ^ 2) ^ a

private theorem polar_beta (hn : 1 ≤ n) {a : ℝ} (ha : -1 < a) :
    (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * radial a r) =
      (Gamma ((n : ℝ) / 2) * Gamma (1 + a) / Gamma (n / 2 + (1 + a))) / 2 := by
  let s := (n : ℝ) / 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < 1 + a := by linarith
  let H := fun y : ℝ => (Ioo (0 : ℝ) 1).indicator
    (fun y => y ^ (s - 1) * (1 - y) ^ ((1 + a) - 1)) y
  have hb : (∫ y in Ioi (0 : ℝ), H y) = Gamma s * Gamma (1 + a) / Gamma (s + (1 + a)) := by
    unfold H
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
    exact beta01 hs ht
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm, ← integral_const_mul, ← hb,
    ← integral_comp_rpow_Ioi_of_pos (g := H) (by norm_num : (0 : ℝ) < 2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  simp only [smul_eq_mul, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  by_cases h : r < 1
  · have hm : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    unfold H
    rw [radial, ite_eq_left h, indicator_of_mem hm, add_sub_cancel_left]
    have he : r * (r ^ 2) ^ (s - 1) = r ^ (n - 1) := by
      rw [← Real.rpow_natCast_mul hr.le, mul_comm, ← Real.rpow_add_one hr.ne',
        ← Real.rpow_natCast r (n - 1), Nat.cast_sub hn]
      push_cast; unfold s; congr 1; ring
    rw [← he]; ring
  · have hm : r ^ 2 ∉ Ioo (0 : ℝ) 1 := fun he => by nlinarith [he.2]
    simp [radial, h, H, hm]

theorem weight_integral_ball (hn : 1 ≤ n) {a : ℝ} (ha : -1 < a) :
    (∫ p in ball n, weight a p ∂angular n) = weylConst a n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have ht : 0 < 1 + a := by linarith
  have hv : volume.real (Metric.ball (0 : Euc n) 1) =
      √π ^ n / Gamma ((n : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hid : (ball n).indicator (weight a) = fun p => radial a ‖p‖ := by
    ext p
    simp [Set.indicator, ball, Metric.mem_ball, weight, radial]
  rw [angular, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← integral_indicator (show MeasurableSet (ball n) from Metric.isOpen_ball.measurableSet), hid,
    integral_fun_norm_addHaar volume (radial a), finrank_euclideanSpace_fin, hv]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rw [polar_beta hn ha]
  have he : (4 * π) ^ ((n : ℝ) / 2) * √π ^ n = (2 * π) ^ n := by
    rw [show (n : ℝ) / 2 = 1/2 * (n : ℝ) by ring,
      Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← mul_pow,
      Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num,
      mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
  rw [weylConst, Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0),
    add_comm ((n : ℝ) / 2) (1 + a), ← he]
  field_simp

theorem ball_weight (hn : 1 ≤ n) {a : ℝ} (ha : -1 < a) {A : Euc n → ℝ}
    (hh : ∀ p ∈ ball n, A p = weight a p) :
    IntegrableOn A (ball n) (angular n) ∧ (∫ p in ball n, A p ∂angular n) = weylConst a n := by
  have he : (∫ p in ball n, A p ∂angular n) = weylConst a n :=
    (setIntegral_congr_fun Metric.isOpen_ball.measurableSet hh).trans (weight_integral_ball hn ha)
  refine ⟨?_, he⟩
  by_contra hi
  rw [integral_undef hi] at he
  exact (weyl_pos ha n).ne he

theorem ball_height (hn : 1 ≤ n) :
    IntegrableOn height (ball n) (angular n) ∧
    (∫ p in ball n, height p ∂angular n) = weylConst (1/2) n :=
  ball_weight hn (by norm_num : (-1 : ℝ) < 1/2)
    (fun _ _ => Real.sqrt_eq_rpow _)

theorem ball_height_pos {p : Euc n} (hp : p ∈ ball n) : 0 < 1 - ‖p‖ ^ 2 := by
  have hh : ‖p‖ < 1 := by simpa [ball] using hp
  nlinarith [norm_nonneg p]

theorem ball_inv (hn : 1 ≤ n) :
    IntegrableOn (fun p => 1 / height p) (ball n) (angular n) ∧
    (∫ p in ball n, 1 / height p ∂angular n) = weylConst (-1/2) n := by
  apply ball_weight hn (by norm_num : (-1 : ℝ) < -1/2)
  intro p hp
  rw [weight, neg_div, Real.rpow_neg (ball_height_pos hp).le, ← Real.sqrt_eq_rpow, one_div]
  rfl

theorem ball_m0 (hn : 1 ≤ n) :
    IntegrableOn m0weight (ball n) (angular n) ∧
    (∫ p in ball n, m0weight p ∂angular n) = weylConst (-3/4) n := by
  apply ball_weight hn (by norm_num : (-1 : ℝ) < -3/4)
  intro p hp
  have ht := ball_height_pos hp
  rw [m0weight, height, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht, one_div, weight,
    show (-3 : ℝ)/4 = -(1/2 + 1/2 * (1/2)) by norm_num, Real.rpow_neg ht.le]

theorem ball_m1 (hn : 1 ≤ n) :
    IntegrableOn m1weight (ball n) (angular n) ∧
    (∫ p in ball n, m1weight p ∂angular n) = weylConst (-1/4) n := by
  apply ball_weight hn (by norm_num : (-1 : ℝ) < -1/4)
  intro p hp
  have ht := ball_height_pos hp
  rw [m1weight, height, Real.sqrt_eq_rpow (1 - ‖p‖ ^ 2), Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, one_div, weight,
    show (-1 : ℝ)/4 = -(1/2 * (1/2)) by norm_num, Real.rpow_neg ht.le]

end Transverse
end Drum
end
