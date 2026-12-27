-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Scale
public import Drum.Proofs.Multiplier

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-- The two nonnegative terms of the projection identity. -/
def block (a b : ℝ) (P v : ℂ) := a * ‖P - v‖ ^ 2 + b * ‖v‖ ^ 2
def transfer (a b : ℝ) := a ^ 2 / (a + b)

theorem transferBounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ transfer a b ∧ transfer a b ≤ a := by
  unfold transfer
  refine ⟨by positivity, ?_⟩
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem blockPos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P v : ℂ) : 0 ≤ block a b P v := by
  unfold block
  positivity

/-- Dual form of weighted Cauchy–Schwarz. The zero denominator is allowed. -/
theorem completeSquare {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P v z : ℂ) :
    a * ‖P‖ ^ 2 + 2 * ⟪z - P, a • v⟫ -
      transfer a b * ‖z‖ ^ 2 ≤ block a b P v := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa [transfer] using blockPos (le_refl (0 : ℝ)) hb P v
  have hp : 0 < a + b := by positivity
  have hn := sq_nonneg ‖(a + b) • v - a • z‖
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos h, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm z v] at hn
  unfold block transfer
  rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, ← mul_assoc (a + b) (a ^ 2 / (a + b)), mul_div_cancel₀ _ hp.ne']
  linarith only [hn]

section Average
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} {v : α → ℂ} {P : ℂ}

theorem waveInt (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hia : Integrable a μ) (hiv : AEStronglyMeasurable (fun x => a x • v x) μ)
    (hie : Integrable (fun x => block (a x) (b x) P (v x)) μ) :
    Integrable (fun x => a x • v x) μ := by
  refine ((hia.mul_const (1 + ‖P‖)).add hie).mono' hiv (Eventually.of_forall ?_)
  intro x
  dsimp only [block, Pi.add_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha x)]
  have ht : ‖v x‖ ≤ ‖P‖ + ‖P - v x‖ := by
    convert norm_sub_le P (P - v x) using 2
    simp
  have h : ‖v x‖ ≤ 1 + ‖P‖ + ‖P - v x‖ ^ 2 := by nlinarith [sq_nonneg (‖P - v x‖ - 1)]
  linarith only [mul_le_mul_of_nonneg_left h (ha x), mul_nonneg (hb x) (sq_nonneg ‖v x‖)]

/-- The same estimate works for a single cutoff and for the joint
    distribution of cutoff and momentum. -/
theorem averageSquare (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hia : Integrable a μ) (hma : (∫ x, a x ∂μ) = 1)
    (hiv : Integrable (fun x => a x • v x) μ)
    (hit : Integrable (fun x => transfer (a x) (b x)) μ)
    (hie : Integrable (fun x => block (a x) (b x) P (v x)) μ)
    {T : ℝ} (ht : 0 < T) (he : (∫ x, transfer (a x) (b x) ∂μ) = T) :
    let u := ∫ x, a x • v x ∂μ
    ‖P - u‖ ^ 2 + (T⁻¹ - 1) * ‖u‖ ^ 2 ≤ ∫ x, block (a x) (b x) P (v x) ∂μ := by
  intro u
  let z := T⁻¹ • u
  have hi : Integrable (fun x => ⟪z - P, a x • v x⟫) μ :=
    hiv.const_inner (z - P)
  have hl := integral_mono
    (((hia.mul_const (‖P‖ ^ 2)).add (hi.const_mul 2)).sub (hit.mul_const (‖z‖ ^ 2)))
    hie (fun x => completeSquare (ha x) (hb x) P (v x) z)
  have hi' : Integrable (fun x => a x * ‖P‖ ^ 2 + 2 * ⟪z - P, a x • v x⟫) μ :=
    (hia.mul_const _).add (hi.const_mul _)
  simp only [Pi.sub_apply, Pi.add_apply] at hl
  rw [integral_sub hi' (hit.mul_const _),
    integral_add (hia.mul_const _) (hi.const_mul _), integral_mul_const, integral_const_mul,
    integral_mul_const, hma, he, integral_inner hiv] at hl
  apply le_trans (le_of_eq ?_) hl
  change _ = 1 * ‖P‖ ^ 2 + 2 * ⟪z - P, u⟫ - T * ‖z‖ ^ 2
  unfold z
  rw [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  field_simp
  ring

end Average

end Projection

end Drum
end
