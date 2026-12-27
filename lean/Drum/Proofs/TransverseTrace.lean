-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseKernel
public import Drum.Proofs.TransverseGamma

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {f : Vec m}

def coeff (n : ℕ) := π * weylConst 0 (n+1) * countVariationFactor (n+1)

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n :=
  mul_nonneg (mul_pos Real.pi_pos (weylConst_pos le_rfl _)).le (factor_nonneg _)

theorem coeff_le (n : ℕ) :
    √π / (2 * √2) * √(weylConst (-3/4) n * weylConst (-1/4) n) / √n ≤ coeff n := by
  by_cases h : n = 0
  · simp [h, coeff, countVariationFactor]
  have hh := div_le_div_of_nonneg_right (moment_bound n) (Real.sqrt_nonneg (n : ℝ))
  rw [neg_half_weyl n, half_weyl n] at hh
  refine hh.trans_eq ?_
  unfold coeff countVariationFactor
  rw [ite_eq_right (show n + 1 ≠ 1 by omega), Nat.cast_succ, add_sub_cancel_right]
  ring

/-- Bounds for the two rows sampled at one spatial point. The second
row is a directional derivative along a vector of length G. -/
structure RowBounds (n : ℕ) (f u v : Vec m) (G : ℝ) : Prop where
  u0 : m0 f u ≤ weylConst (-3/4) n
  u1 : m1 f u ≤ weylConst (-1/4) n
  v0 : m0 f v ≤ (G / √n) ^ 2 * weylConst (-3/4) n
  v1 : m1 f v ≤ (G / √n) ^ 2 * weylConst (-1/4) n

theorem point_bound (hf : ∀ i, 0 < f i) {u z : Vec m} {G : ℝ} (hG : 0 ≤ G)
    (h : RowBounds n f u z G) :
    DiagBound (commutator f u z) (2 * coeff n * G) := by
  refine (four_bound hf (weyl_pos (by norm_num : (-1 : ℝ) < -3/4) n).le
    (div_nonneg hG (Real.sqrt_nonneg _)) h.u0 h.u1 h.v0 h.v1).mono ?_
  have hh := mul_le_mul_of_nonneg_right (coeff_le n) hG
  rw [div_mul_eq_mul_div, mul_div_assoc] at hh
  linarith only [hh]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

def wedge (u z : Vec m) (i j : Fin m) := u i * z j - z i * u j

theorem integrated_commutator (hf : ∀ i, 0 < f i) (u z : Y → Vec m)
    (G : Y → ℝ) (hG : ∀ y, 0 ≤ G y) (hi : Integrable G μ)
    (hrow : ∀ y, RowBounds n f (u y) (z y) (G y))
    (hint : ∀ i j, Integrable (fun y => wedge (u y) (z y) i j) μ)
    (T H : Mat m)
    (hibp : ∀ i j, (f i ^ 2 - f j ^ 2) * T i j = ∫ y, wedge (u y) (z y) i j ∂μ)
    (hh : ∀ i j, H i j = (f i - f j) ^ 2 * T i j / (2 * √(f i) * √(f j))) :
    negativeTrace H ≤ coeff n * ∫ y, G y ∂μ := by
  let F := fun y => commutator f (u y) (z y)
  have he (i j : Fin m) : (fun y => F y i j) =
      fun y => (f i - f j) * wedge (u y) (z y) i j /
        (2 * √(f i) * √(f j) * (f i + f j)) := rfl
  have he' : Entries μ F := by
    intro i j
    rw [he]
    exact ((hint i j).const_mul _).div_const _
  have hc := DiagBound.integral he' (hi.const_mul (2 * coeff n))
    (Eventually.of_forall fun y => point_bound hf (hG y) (hrow y))
  have hav : avg μ F = H := by
    ext i j
    have h1 := hf i
    have h2 := hf j
    change (∫ y, F y i j ∂μ) = H i j
    rw [he, integral_div, integral_const_mul, ← hibp, hh]
    field_simp
    ring
  have htr : Matrix.trace H = 0 := by
    unfold Matrix.trace
    simp [Matrix.diag_apply, hh]
  rw [hav, integral_const_mul] at hc
  exact (hc.negative htr).trans_eq (by ring)

def sumPlus (f u : Vec m) := ∑ i, f i * u i ^ 2
def sumMinus (f u : Vec m) := ∑ i, u i ^ 2 / f i

/-- Exact diagonal trace calculation in a finite real frame. -/
theorem trace_signal (u : Y → Vec m) (W Q : Y → ℝ) {P R : Mat m}
    (hp : ∀ i, Integrable (fun y => W y * u y i ^ 2) μ)
    (hr : ∀ i, Integrable (fun y => Q y * u y i ^ 2) μ)
    (hP : ∀ i, P i i = ∫ y, W y * u y i ^ 2 ∂μ)
    (hR : ∀ i, R i i = ∫ y, Q y * u y i ^ 2 ∂μ) {a b : ℝ}
    (h₁ : ∀ y, sumPlus f (u y) = a) (h₂ : ∀ y, sumMinus f (u y) = b) :
    (∑ i, f i * P i i) - (∑ i, R i i / f i) = a * (∫ y, W y ∂μ) - b * ∫ y, Q y ∂μ := by
  simp_rw [hP, hR, ← integral_const_mul, ← integral_div]
  rw [← integral_finsetSum _ (fun i _ => (hp i).const_mul (f i)),
    ← integral_finsetSum _ (fun i _ => (hr i).div_const (f i))]
  congr 1
  · apply integral_congr_ae
    filter_upwards with y
    rw [← h₁ y, sumPlus, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · apply integral_congr_ae
    filter_upwards with y
    rw [← h₂ y, sumMinus, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

end Transverse
end Drum
end
