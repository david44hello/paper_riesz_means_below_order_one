-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Mixture

/-- The symmetric beta integral on the unit interval. -/
private theorem unit_beta {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∫ y in Ioo (0 : ℝ) 1, y ^ (a - 1) * (1 - y) ^ (-a)) = π / sin (π * a) := by
  let b := 1 - a
  have hb : 0 < b := sub_pos.mpr ha'
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) zero_lt_one
  rw [Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)] at h
  rw [← Real.Gamma_mul_Gamma_one_sub]
  have he : -a = b - 1 := by unfold b; ring
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have heq : (∫ y in (0 : ℝ)..1, ((y ^ (a - 1) * (1 - y) ^ (b - 1) : ℝ) : ℂ)) =
      ∫ y in (0 : ℝ)..1, (y : ℂ) ^ ((a : ℂ) - 1) * ((1 : ℂ) - y) ^ ((b : ℂ) - 1) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hy.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hy.2), Complex.ofReal_sub, Complex.ofReal_one]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [heq, h, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.ofReal_add, show a + b = 1 by unfold b; ring, Complex.ofReal_one,
    Complex.Gamma_one, div_one]

private theorem half_line_beta {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∫ x in Ioi (0 : ℝ), x ^ (a - 1) / (1 + x)) = π / sin (π * a) := by
  let f := fun x : ℝ => x / (1 + x)
  let f' := fun x : ℝ => 1 / (1 + x) ^ 2
  have hi : InjOn f (Ioi 0) := by
    intro x hx y hy he
    change 0 < x at hx
    change 0 < y at hy
    unfold f at he
    rw [div_eq_div_iff (by positivity) (by positivity)] at he
    linarith
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 0 < x at hx
      exact ⟨div_pos hx (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    · rintro ⟨hy, hy'⟩
      have h1 := sub_pos.mpr hy'
      refine ⟨y / (1 - y), div_pos hy h1, ?_⟩
      unfold f; field_simp; ring
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi 0) x := by
    intro x hx
    change 0 < x at hx
    have he := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) (by dsimp; positivity)
    simp only [one_mul, mul_one, add_sub_cancel_right] at he
    exact he.hasDerivWithinAt
  rw [← unit_beta ha ha', ← him,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  have h1 : 0 < 1 + x := by positivity
  dsimp only [f, f']
  rw [smul_eq_mul, abs_of_pos (by positivity),
    show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring,
    Real.div_rpow hx.le h1.le, Real.div_rpow zero_le_one h1.le, Real.one_rpow,
    Real.rpow_neg h1.le, Real.rpow_sub_one h1.ne']
  field_simp

def mon (n j : ℕ) (x : ℝ) : ℝ := x ^ j / (1 + x ^ n)

/-- Mellin integrals of the rational monomials. -/
theorem mon_integral {n j : ℕ} (hj : j + 1 < n) :
    (∫ x in Ioi (0 : ℝ), mon n j x) =
      π / sin (π * (((j : ℝ) + 1) / n)) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a := ((j : ℝ) + 1) / n
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one hn).mpr (by exact_mod_cast hj)
  rw [eq_div_iff hn.ne', mul_comm, ← integral_const_mul, ← half_line_beta ha ha',
    ← integral_comp_rpow_Ioi_of_pos (g := fun x => x ^ (a - 1) / (1 + x)) hn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only [mon]
  rw [smul_eq_mul, ← Real.rpow_mul hx.le, ← mul_div_assoc,
    mul_assoc (n : ℝ), ← mul_div_assoc, ← Real.rpow_add hx,
    show (n : ℝ) - 1 + n * (a - 1) = j by unfold a; field_simp; ring,
    Real.rpow_natCast, Real.rpow_natCast]
  ring

theorem mon_int {n j : ℕ} (hj : j + 1 < n) :
    IntegrableOn (mon n j) (Ioi 0) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < π * (((j : ℝ) + 1) / n) by positivity)
    (mul_lt_of_lt_one_right hπ ((div_lt_one hn).mpr (by exact_mod_cast hj)))
  by_contra hi
  have he := mon_integral hj
  rw [integral_undef hi] at he
  exact (show 0 < π / sin (π * (((j : ℝ) + 1) / n)) / n by positivity).ne he

end Mixture
end Drum
end
