-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseLaplace

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {f : Vec m}

def lo (f u : Vec m) : Vec m := fun j => u j / √(f j)
def hi (f u : Vec m) : Vec m := fun j => u j * √(f j)
def m0 (f u : Vec m) := ∑ j, u j ^ 2 / (f j * √(f j))
def m1 (f u : Vec m) := ∑ j, u j ^ 2 / √(f j)

theorem moment_lo (hf : ∀ j, 0 < f j) (u : Vec m) :
    moment f (lo f u) (1/2) = √π / √2 * m0 f u := by
  unfold moment lo m0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hf j
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one,
    Real.sqrt_one, Real.sqrt_mul (by norm_num), div_pow, Real.sq_sqrt h.le]
  field_simp

theorem moment_hi (hf : ∀ j, 0 < f j) (u : Vec m) :
    moment f (hi f u) (3/2) = √π / (4 * √2) * m1 f u := by
  unfold moment hi m1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hf j
  rw [show (3 : ℝ) / 2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_add_one (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), mul_pow,
    Real.sq_sqrt h.le]
  field_simp
  ring

/-- Kernel after transverse integration by parts. Here u is the row of
real Fourier modes and v is the row of directional derivatives along ∇W. -/
def commutator (f u v : Vec m) : Mat m := Matrix.of fun i j =>
  (f i - f j) * (u i * v j - v i * u j) / (2 * √(f i) * √(f j) * (f i + f j))

theorem trace_commutator (f u v : Vec m) : Matrix.trace (commutator f u v) = 0 := by
  simp [Matrix.trace, commutator]

/-- The four exact rank-one Laplace integrals. -/
theorem four_terms (hf : ∀ j, 0 < f j) (u v : Vec m) :
    commutator f u v = (1 / 2 : ℝ) •
      ((laplace f (hi f u) (lo f v) - laplace f (lo f u) (hi f v)) -
       (laplace f (hi f v) (lo f u) - laplace f (lo f v) (hi f u))) := by
  ext i j
  have hi' := hf i
  have hj' := hf j
  simp only [commutator, Matrix.of_apply, laplace, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, hi, lo]
  field_simp
  simp only [Real.sq_sqrt hi'.le, Real.sq_sqrt hj'.le]
  ring


private theorem product_le {u v : Vec m} {r s k : ℝ} (hf : ∀ j, 0 < f j)
    (hk : 0 ≤ k)
    (huv : m0 f u * m1 f v ≤ k ^ 2 * (r * s)) :
    √(moment f (lo f u) (1/2)) * √(moment f (hi f v) (3/2)) ≤
      √π / (2 * √2) * √(r * s) * k := by
  have h0 : 0 ≤ m0 f u := Finset.sum_nonneg fun j _ => by have := hf j; positivity
  rw [moment_lo hf, moment_hi hf, ← Real.sqrt_mul (by positivity)]
  rw [show √π / √2 * m0 f u * (√π / (4 * √2) * m1 f v) =
      (√π / (2 * √2)) ^ 2 * (m0 f u * m1 f v) by ring]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left huv (sq_nonneg _))).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  ring

/-- A pointwise estimate using only two moments of each of the two rows.
For the frequency ball k is |∇W| / √n and r,s have orders -3/4,-1/4. -/
theorem four_bound (hf : ∀ j, 0 < f j) {u v : Vec m} {r s k : ℝ}
    (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hu0 : m0 f u ≤ r) (hu1 : m1 f u ≤ s)
    (hv0 : m0 f v ≤ k ^ 2 * r) (hv1 : m1 f v ≤ k ^ 2 * s) :
    DiagBound (commutator f u v) (2 * (√π / (2 * √2) * √(r * s) * k)) := by
  have hn (w : Vec m) : 0 ≤ m1 f w := Finset.sum_nonneg fun _ _ => by positivity
  have hab := product_le (r := r) (s := s) (u := u) (v := v) hf hk
    ((mul_le_mul hu0 hv1 (hn v) hr).trans_eq (by ring))
  have hba := product_le (r := r) (s := s) (u := v) (v := u) hf hk
    ((mul_le_mul hv0 hu1 (hn u) (by positivity)).trans_eq (by ring))
  have hl (a b : Vec m) := laplace_bound hf (lo f a) (hi f b)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 3/2) (by norm_num)
  have hh (a b : Vec m) := laplace_bound hf (hi f a) (lo f b)
    (by norm_num : (0 : ℝ) < 3/2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  rw [four_terms hf]
  have h1 := ((hh u v).mono ((mul_comm _ _).le.trans hba)).sub ((hl u v).mono hab)
  have h2 := ((hh v u).mono ((mul_comm _ _).le.trans hab)).sub ((hl v u).mono hba)
  exact ((h1.sub h2).smul (by norm_num : (0 : ℝ) ≤ 1/2)).mono (le_of_eq (by ring))

end Transverse
end Drum
end
