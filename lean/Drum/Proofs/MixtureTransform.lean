-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount
public import Drum.Proofs.MixtureMoments

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Mixture

def quart (u : ℝ) (j : ℕ) (x : ℝ) := x ^ j / (x ^ 4 + u ^ 4)

private theorem quart_eq {u : ℝ} (hu : 0 < u) (j : ℕ) :
    (∫ x in Ioi (0 : ℝ), quart u j x) =
      (u ^ j / u ^ 3) * (∫ x in Ioi (0 : ℝ), mon 4 j x) := by
  have h := integral_comp_mul_left_Ioi (quart u j) 0 hu
  rw [mul_zero, smul_eq_mul, inv_mul_eq_div] at h
  have he : (fun x => quart u j (u * x)) = fun x => u ^ j / u ^ 4 * mon 4 j x := by
    ext x
    unfold quart mon
    rw [mul_pow, mul_pow, show u ^ 4 * x ^ 4 + u ^ 4 = u ^ 4 * (1 + x ^ 4) by ring]
    field_simp
  rw [he, integral_const_mul] at h
  field_simp at h ⊢
  exact h.symm

private theorem quart_int {u : ℝ} (hu : 0 < u) {j : ℕ} (hj : j ≤ 2) :
    IntegrableOn (quart u j) (Ioi 0) := by
  by_contra hn
  have h := quart_eq hu j
  rw [integral_undef hn] at h
  interval_cases j
  · rw [quart0] at h; exact (show 0 < u ^ 0 / u ^ 3 * (π * √2 / 4) by positivity).ne h
  · rw [quart1] at h; exact (show 0 < u ^ 1 / u ^ 3 * (π * 1 / 4) by positivity).ne h
  · rw [quart2] at h; exact (show 0 < u ^ 2 / u ^ 3 * (π * √2 / 4) by positivity).ne h

def Q (u x : ℝ) :=
  quart u 2 x - (√2 * u ^ 4) * quart u 1 x + (u ^ 4) ^ 2 * quart u 0 x

def P (u x : ℝ) :=
  ((√2 * u ^ 4 * moment 3 x - moment 4 x) + (√2 * moment 1 x - u ^ 4 * moment 0 x)) -
    (u ^ 4) ^ 2 * moment 2 x

def T (u x : ℝ) := moment 2 x * (u ^ 4 / (x ^ 4 + u ^ 4))


private structure Value (f : ℝ → ℝ) (c : ℝ) : Prop where
  int : IntegrableOn f (Ioi 0)
  eval : (∫ x in Ioi (0 : ℝ), f x) = c

variable {f g : ℝ → ℝ} {a b : ℝ}

private theorem Value.add (hf : Value f a) (hg : Value g b) :
    Value (fun x => f x + g x) (a + b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eval, hg.eval]⟩

private theorem Value.sub (hf : Value f a) (hg : Value g b) :
    Value (fun x => f x - g x) (a - b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eval, hg.eval]⟩

private theorem Value.mul (hf : Value f a) (r : ℝ) :
    Value (fun x => r * f x) (r * a) :=
  ⟨hf.int.const_mul _, by rw [integral_const_mul, hf.eval]⟩

private theorem Q_value {u : ℝ} (hu : 0 < u) :
    Value (Q u) (Z * (1 / u - u ^ 2 + u ^ 5)) := by
  have h (j : ℕ) (hj : j ≤ 2) : Value (quart u j) (u ^ j / u ^ 3 * ∫ x in Ioi (0 : ℝ), mon 4 j x) :=
    ⟨quart_int hu hj, quart_eq hu j⟩
  have he := ((h 2 le_rfl).sub ((h 1 (by decide)).mul (√2 * u ^ 4))).add
      ((h 0 (by decide)).mul ((u ^ 4) ^ 2))
  refine ⟨he.int, he.eval.trans ?_⟩
  rw [quart2, quart1, quart0, Z]
  field_simp

private theorem P_value (u : ℝ) : Value (P u) (-u ^ 8 * Z) := by
  have h0 : Value (moment 0) _ := ⟨moment_int (by decide), moment0⟩
  have h1 : Value (moment 1) _ := ⟨moment_int (by decide), moment1⟩
  have h2 : Value (moment 2) _ := ⟨moment_int (by decide), moment2⟩
  have h3 : Value (moment 3) _ := ⟨moment_int (by decide), moment3⟩
  have h4 : Value (moment 4) _ := ⟨moment_int (by decide), moment4⟩
  have he := ((((h3.mul (√2 * u ^ 4)).sub h4).add
    ((h1.mul √2).sub (h0.mul (u ^ 4)))).sub (h2.mul ((u ^ 4) ^ 2)))
  exact ⟨he.int, he.eval.trans (by ring)⟩

/-- A partial fraction identity in x, cleared of the exceptional factor.
All denominators on the right are quartic or independent of u. -/
theorem partial_fraction {u : ℝ} (hu : 0 < u) (x : ℝ) :
    (1 - u ^ 12) * T u x = u ^ 4 * (Q u x + P u x) := by
  have hx := den_pos x
  have hq : 0 < x ^ 4 + u ^ 4 := by positivity
  unfold T Q P quart moment
  field_simp
  unfold den
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem transform_regular {u : ℝ} (hu : 0 < u) (hu' : u ≠ 1) :
    (∫ x in Ioi (0 : ℝ), T u x) = Z * (u ^ 3 / (1 + u ^ 3)) := by
  have hn : 1 - u ^ 12 ≠ 0 := by
    rcases lt_or_gt_of_ne hu' with h | h
    · exact (sub_pos.mpr (pow_lt_one₀ hu.le h (by decide))).ne'
    exact (sub_neg.mpr (one_lt_pow₀ h (by decide))).ne
  have he := (((Q_value hu).add (P_value u)).mul (u ^ 4)).eval
  apply mul_left_cancel₀ hn
  rw [← integral_const_mul, show (fun x => (1 - u ^ 12) * T u x) =
    (fun x => u ^ 4 * (Q u x + P u x)) from funext (partial_fraction hu), he]
  field_simp
  ring


private theorem T_bound {u x : ℝ} (hx : 0 < x) : ‖T u x‖ ≤ moment 2 x := by
  have hd := den_pos x
  have hq : 0 < x ^ 4 + u ^ 4 := by positivity
  have hm : 0 ≤ moment 2 x := by unfold moment; positivity
  rw [T, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm (by positivity : 0 ≤ u ^ 4 / (x ^ 4 + u ^ 4)))]
  exact mul_le_of_le_one_right hm ((div_le_one hq).mpr (le_add_of_nonneg_left (by positivity)))

private theorem T_int (u : ℝ) : IntegrableOn (T u) (Ioi 0) := by
  have hm : Measurable (T u) := by unfold T moment den; fun_prop
  apply Integrable.mono' (moment_int (show 2 ≤ 4 by decide)) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact T_bound hx

/-- Inversion x ↦ 1/x exchanges the two parts of the mass at u = 1. -/
theorem transform_one : (∫ x in Ioi (0 : ℝ), T 1 x) = Z * (1 ^ 3 / (1 + 1 ^ 3)) := by
  have hi : (∫ x in Ioi (0 : ℝ), moment 2 x - T 1 x) = ∫ x in Ioi (0 : ℝ), T 1 x := by
    rw [← integral_comp_rpow_Ioi (T 1) (by norm_num : (-1 : ℝ) ≠ 0)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    have hd := den_pos x
    have hd' := den_pos x⁻¹
    have hq : 0 < x ^ 4 + 1 := by positivity
    have hq' : 0 < x⁻¹ ^ 4 + 1 := by positivity
    dsimp only [T, moment]
    rw [smul_eq_mul, abs_neg, abs_one, Real.rpow_neg_one,
      show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_two]
    have he : den x⁻¹ = den x / x ^ 6 := by unfold den; field_simp; ring
    simp only [one_pow, he, inv_pow]
    field_simp
    ring
  rw [integral_sub (moment_int (by decide)) (T_int 1), moment2] at hi
  linarith only [hi]

theorem transform {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in Ioi (0 : ℝ), T u x) = Z * (u ^ 3 / (1 + u ^ 3)) := by
  rcases hu.eq_or_lt with rfl | h
  · simp [T]
  by_cases he : u = 1
  · subst u; exact transform_one
  exact transform_regular h he

end Mixture
end Drum
end
