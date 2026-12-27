-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount
public import Drum.Proofs.MixtureBeta

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Mixture

private theorem evaluate {j n : ℕ} (hj : j + 1 < n) {z : ℝ}
    (he : sin (π * (((j : ℝ) + 1) / n)) * z = 1) :
    (∫ x in Ioi (0 : ℝ), mon n j x) = π * z / n := by
  have hn : sin (π * (((j : ℝ) + 1) / n)) ≠ 0 := by
    intro hh; rw [hh, zero_mul] at he; norm_num at he
  rw [mon_integral hj]
  congr 1
  rw [div_eq_iff hn, mul_assoc, mul_comm z, he, mul_one]

private theorem reflect {j k n : ℕ} (h : j + k + 2 = n) :
    (∫ x in Ioi (0 : ℝ), mon n j x) = ∫ x in Ioi (0 : ℝ), mon n k x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (j : ℝ) + k + 2 = n := by exact_mod_cast h
  rw [mon_integral (show j + 1 < n by omega), mon_integral (show k + 1 < n by omega),
    show π * (((j : ℝ) + 1) / n) = π - π * (((k : ℝ) + 1) / n) by
      field_simp; linarith only [he], Real.sin_pi_sub]

private theorem sin_twelve (b : ℝ) (hb : b ^ 2 = 1) :
    (√2 / 2 * (√3 / 2) - b * (√2 / 2 * (1 / 2))) * (√2 * (√3 + b)) = 1 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    _ = (√2) ^ 2 * ((√3) ^ 2 - b ^ 2) / 4 := by ring
    _ = 1 := by rw [h2, h3, hb]; norm_num

theorem mon0 : (∫ x in Ioi (0 : ℝ), mon 12 0 x) = π * (√2 * (√3 + 1)) / 12 := by
  apply evaluate (by decide : 0 + 1 < (12 : ℕ))
  rw [show π * (((↑(0 : ℕ) : ℝ) + 1) / (↑(12 : ℕ))) = π / 4 - π / 6 by push_cast; ring,
    Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_six,
    Real.cos_pi_div_six]
  simpa using sin_twelve 1 (by norm_num)

theorem mon1 : (∫ x in Ioi (0 : ℝ), mon 12 1 x) = π * 2 / 12 := by
  apply evaluate (by decide : 1 + 1 < (12 : ℕ))
  rw [show π * (((↑(1 : ℕ) : ℝ) + 1) / (↑(12 : ℕ))) = π / 6 by push_cast; ring,
    Real.sin_pi_div_six]; norm_num

theorem mon2 : (∫ x in Ioi (0 : ℝ), mon 12 2 x) = π * √2 / 12 := by
  apply evaluate (by decide : 2 + 1 < (12 : ℕ))
  rw [show π * (((↑(2 : ℕ) : ℝ) + 1) / (↑(12 : ℕ))) = π / 4 by push_cast; ring,
    Real.sin_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem mon3 : (∫ x in Ioi (0 : ℝ), mon 12 3 x) = π * (2 * √3 / 3) / 12 := by
  apply evaluate (by decide : 3 + 1 < (12 : ℕ))
  rw [show π * (((↑(3 : ℕ) : ℝ) + 1) / (↑(12 : ℕ))) = π / 3 by push_cast; ring,
    Real.sin_pi_div_three]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem mon4 : (∫ x in Ioi (0 : ℝ), mon 12 4 x) = π * (√2 * (√3 + -1)) / 12 := by
  apply evaluate (by decide : 4 + 1 < (12 : ℕ))
  rw [show π * (((↑(4 : ℕ) : ℝ) + 1) / (↑(12 : ℕ))) = π / 4 + π / 6 by push_cast; ring,
    Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_six,
    Real.cos_pi_div_six]
  simpa using sin_twelve (-1) (by norm_num)

theorem mon5 : (∫ x in Ioi (0 : ℝ), mon 12 5 x) = π * 1 / 12 := by
  apply evaluate (by decide : 5 + 1 < (12 : ℕ))
  rw [show π * (((↑(5 : ℕ) : ℝ) + 1) / (↑(12 : ℕ))) = π / 2 by push_cast; ring,
    Real.sin_pi_div_two, one_mul]

theorem quart0 : (∫ x in Ioi (0 : ℝ), mon 4 0 x) = π * √2 / 4 := by
  apply evaluate (by decide : 0 + 1 < (4 : ℕ))
  rw [show π * (((↑(0 : ℕ) : ℝ) + 1) / (↑(4 : ℕ))) = π / 4 by push_cast; ring,
    Real.sin_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem quart1 : (∫ x in Ioi (0 : ℝ), mon 4 1 x) = π * 1 / 4 := by
  apply evaluate (by decide : 1 + 1 < (4 : ℕ))
  rw [show π * (((↑(1 : ℕ) : ℝ) + 1) / (↑(4 : ℕ))) = π / 2 by push_cast; ring,
    Real.sin_pi_div_two, one_mul]

theorem quart2 : (∫ x in Ioi (0 : ℝ), mon 4 2 x) = π * √2 / 4 := by
  rw [reflect (k := 0) (show 2 + 0 + 2 = (4 : ℕ) by decide), quart0]

/-- Rational density after r = x⁴, before normalization. -/
def den (x : ℝ) := 1 - √2 * x ^ 3 + x ^ 6
def moment (j : ℕ) (x : ℝ) := x ^ j / den x

theorem den_pos (x : ℝ) : 0 < den x := by
  unfold den
  nlinarith [sq_nonneg (x ^ 3 - √2 / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem conjugate (x : ℝ) :
    den x * (1 + √2 * x ^ 3 + x ^ 6) = 1 + x ^ 12 := by
  unfold den
  linear_combination - x ^ 6 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem decompose (j : ℕ) :
    moment j = fun x => (mon 12 j x + √2 * mon 12 (j + 3) x) + mon 12 (j + 6) x := by
  ext x
  have hd := den_pos x
  have hp : 0 < 1 + x ^ 12 := by positivity
  unfold moment mon
  rw [pow_add, pow_add]
  field_simp
  linear_combination - x ^ j * conjugate x

theorem moment_int {j : ℕ} (hj : j ≤ 4) : IntegrableOn (moment j) (Ioi 0) := by
  rw [decompose j]
  exact ((mon_int (show j + 1 < 12 by omega)).add
    ((mon_int (show j + 3 + 1 < 12 by omega)).const_mul _)).add (mon_int (by omega))

theorem moment_eq {j : ℕ} (hj : j ≤ 4) :
    (∫ x in Ioi (0 : ℝ), moment j x) =
      ((∫ x in Ioi (0 : ℝ), mon 12 j x) + √2 * (∫ x in Ioi (0 : ℝ), mon 12 (j + 3) x)) +
      ∫ x in Ioi (0 : ℝ), mon 12 (j + 6) x := by
  have hi := mon_int (show j + 1 < 12 by omega)
  have hj' := (mon_int (show j + 3 + 1 < 12 by omega)).const_mul (√2)
  have hk := mon_int (show j + 6 + 1 < 12 by omega)
  have h1 : IntegrableOn (fun x => mon 12 j x + √2 * mon 12 (j+3) x) (Ioi 0) := hi.add hj'
  rw [decompose j, integral_add h1 hk,
    integral_add hi hj', integral_const_mul]

private theorem ref6 : (∫ x in Ioi (0 : ℝ), mon 12 6 x) = ∫ x in Ioi (0 : ℝ), mon 12 4 x :=
  reflect (by decide)
private theorem ref7 : (∫ x in Ioi (0 : ℝ), mon 12 7 x) = ∫ x in Ioi (0 : ℝ), mon 12 3 x :=
  reflect (by decide)
private theorem ref8 : (∫ x in Ioi (0 : ℝ), mon 12 8 x) = ∫ x in Ioi (0 : ℝ), mon 12 2 x :=
  reflect (by decide)
private theorem ref9 : (∫ x in Ioi (0 : ℝ), mon 12 9 x) = ∫ x in Ioi (0 : ℝ), mon 12 1 x :=
  reflect (by decide)
private theorem ref10 : (∫ x in Ioi (0 : ℝ), mon 12 10 x) = ∫ x in Ioi (0 : ℝ), mon 12 0 x :=
  reflect (by decide)

theorem moment0 : (∫ x in Ioi (0 : ℝ), moment 0 x) = π * √2 * (2 * √3 / 9) := by
  rw [moment_eq (show 0 ≤ 4 by decide)]
  norm_num only [Nat.reduceAdd]
  rw [mon0, mon3, ref6, mon4]
  ring

theorem moment1 : (∫ x in Ioi (0 : ℝ), moment 1 x) = π * (2 * √3 / 9) := by
  rw [moment_eq (show 1 ≤ 4 by decide)]
  norm_num only [Nat.reduceAdd]
  rw [mon1, mon4, ref7, mon3]
  linear_combination π * (√3 - 1) / 12 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

def Z := π * √2 / 4
theorem Z_pos : 0 < Z := by unfold Z; positivity

theorem moment2 : (∫ x in Ioi (0 : ℝ), moment 2 x) = Z := by
  rw [moment_eq (show 2 ≤ 4 by decide)]
  norm_num only [Nat.reduceAdd]
  rw [ref8, mon2, mon5]
  unfold Z; ring

theorem moment3 : (∫ x in Ioi (0 : ℝ), moment 3 x) = π * (2 * √3 / 9) := by
  rw [moment_eq (show 3 ≤ 4 by decide)]
  norm_num only [Nat.reduceAdd]
  rw [mon3, ref6, ref9, mon4, mon1]
  linear_combination π * (√3 - 1) / 12 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem moment4 : (∫ x in Ioi (0 : ℝ), moment 4 x) = π * √2 * (2 * √3 / 9) := by
  rw [moment_eq (show 4 ≤ 4 by decide)]
  norm_num only [Nat.reduceAdd]
  rw [mon4, ref7, ref10, mon3, mon0]
  ring

end Mixture
end Drum
end
