-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialAngles

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

open Complex (I)
def HasAngle (z : ℂ) (x : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ z = r * Complex.exp (x * I)

theorem HasAngle.mul {z w : ℂ} {x y : ℝ} (h : HasAngle z x) (k : HasAngle w y) :
    HasAngle (z*w) (x+y) := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := k
  refine ⟨r*s,mul_pos hr hs,?_⟩
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul]; ring

theorem HasAngle.pos {z : ℂ} {x r : ℝ} (h : HasAngle z x) (hr : 0 < r) :
    HasAngle (r*z) x := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨r*s,mul_pos hr hs,by rw [Complex.ofReal_mul,mul_assoc]⟩

theorem HasAngle.sum {ι : Type} [Fintype ι] {z : ι → ℂ} {x : ι → ℝ}
    (h : ∀ i, HasAngle (z i) (x i)) :
    HasAngle (∏ i, z i) (∑ i, x i) := by
  unfold HasAngle at h
  choose r hr he using h
  refine ⟨∏ i, r i, Finset.prod_pos (fun i _ => hr i),?_⟩
  simp_rw [he,Finset.prod_mul_distrib,Complex.ofReal_prod,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]

theorem angle_linear (x : ℝ) : HasAngle ((x:ℂ)+I) (θ x) := by
  have hp : 0 < √(1+x^2) := by positivity
  refine ⟨_,hp,?_⟩
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,sub_zero,add_zero]
  · simp [θ,Real.cos_pi_div_two_sub,Real.sin_arctan,
      mul_div_cancel₀ _ hp.ne']
  · simp [θ,Real.sin_pi_div_two_sub,Real.cos_arctan,hp.ne']

theorem angle_step (x : ℝ) : HasAngle (1+x*I) (Real.arctan x) := by
  have hp : 0 < √(1+x^2) := by positivity
  refine ⟨_,hp,?_⟩
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,sub_zero,add_zero]
  · simp [Real.cos_arctan,hp.ne']
  · simp [Real.sin_arctan,mul_div_cancel₀ _ hp.ne']

theorem HasAngle.increment {z : ℂ} {x y u : ℝ} (h : HasAngle z y) (k : HasAngle z (x+u))
    (lo : 0 ≤ y-x) (hi : y-x ≤ 2*π) (hp : 0 < u) (hu : u < π) :
    y = x+u := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := k
  have hrs := congrArg norm (he.symm.trans hf)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hs,
    Complex.norm_exp_ofReal_mul_I,mul_one] at hrs
  subst s
  have ha := mul_left_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne') (he.symm.trans hf)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ha
  have hni : y = x + u + (n:ℝ) * (2 * π) := by
    have hh := congrArg Complex.im hn
    simpa [Complex.mul_im] using hh
  rcases lt_trichotomy n 0 with hn'|hn'|hn'
  · have hm : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith [mul_le_mul_of_nonneg_right hm pi_pos.le,pi_pos]
  · simpa [hn'] using hni
  · have hm : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right hm pi_pos.le,pi_pos]

end Flow

end Axial
end Drum
end
