-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileDefect

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! The A2 orientation identity at a fixed center. Integration by parts
uses the Gaussian with its first two derivatives bounded, and the
integrability of the approximant and its gradient. -/

def axis (i : Fin d) : Euc d := EuclideanSpace.single i 1

theorem axis_norm (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]

theorem axis_dot (x : Euc d) (i : Fin d) : ⟪x,axis i⟫ = x i := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem dot_sum (x y : Euc d) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem coord_le (x : Euc d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa [axis_dot,axis_norm] using abs_real_inner_le_norm x (axis i)

theorem grad_cont {v : Euc d → ℝ} (hv : Trial v) : Continuous (grad v) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
    (hv.smooth.continuous_fderiv one_ne_zero)

theorem grad_dot (v : Euc d → ℝ) (x w : Euc d) :
    ⟪grad v x,w⟫ = fderiv ℝ v x w :=
  InnerProductSpace.toDual_symm_apply

theorem grad_axis (v : Euc d → ℝ) (x : Euc d) (i : Fin d) :
    fderiv ℝ v x (axis i) = grad v x i := by rw [← grad_dot,axis_dot]

def lead (x : Euc d) (i : Fin d) (y : Euc d) := G (x-y) * ⟪x-y,axis i⟫

theorem lead_diff (x : Euc d) (i : Fin d) : Differentiable ℝ (lead x i) := by
  unfold lead G
  have h : Differentiable ℝ (fun y : Euc d => x-y) := differentiable_const _ |>.sub differentiable_id
  have hi : Differentiable ℝ (fun y : Euc d => ⟪x-y,axis i⟫) :=
    h.inner ℝ (differentiable_const _)
  have hn : Differentiable ℝ (fun y : Euc d => ‖x-y‖^2) := fun y =>
    (h y).hasFDerivAt.norm_sq.differentiableAt
  simp_rw [div_eq_mul_inv]
  have he : Differentiable ℝ (fun y : Euc d => Real.exp (-(‖x-y‖^2)*(2:ℝ)⁻¹)) :=
    Real.differentiable_exp.comp (hn.neg.mul (differentiable_const _))
  exact (he.mul (differentiable_const _)).mul hi

theorem lead_deriv (x y : Euc d) (i : Fin d) :
    fderiv ℝ (lead x i) y (axis i) = G (x-y) * ((x-y) i ^ 2 - 1) := by
  let e := axis i
  have h : HasDerivAt (fun t : ℝ => y+t • e) e 0 := by
    simpa only [zero_add,one_smul] using! ((hasDerivAt_const (0:ℝ) y).add
      ((hasDerivAt_id' (0:ℝ)).smul_const e))
  have hx := ((lead_diff x i) (y+(0:ℝ) • e)).hasFDerivAt
  have h0 := HasFDerivAt.comp_hasDerivAt (0:ℝ) hx h
  have h1 := (hasDerivAt_const (0:ℝ) x).sub h
  have h2 := ((h1.norm_sq.neg.div_const 2).exp.div_const
    ((Real.sqrt (2*Real.pi))^d)).mul (h1.inner ℝ (hasDerivAt_const (0:ℝ) e))
  have H := h0.unique h2
  simp only [Pi.neg_apply,Pi.sub_apply,zero_smul,add_zero,zero_sub,inner_zero_right,
    inner_neg_left,inner_neg_right,real_inner_self_eq_norm_sq,e,axis_norm,axis_dot] at H
  unfold G
  rw [H]
  ring

theorem G_cont : Continuous (G (d := d)) := by unfold G; fun_prop

theorem lapG_cont : Continuous (lapG (d := d)) := by have := G_cont (d:=d); unfold lapG; fun_prop

theorem G_bound (z : Euc d) : G z * (1 + ‖z‖^2) ≤ 2 := by
  have h : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h1 := one_le_pow₀ h (n:=d)
  have h2 : 1 + ‖z‖^2 ≤ Real.exp (‖z‖^2/2) * 2 := by
    linarith [Real.add_one_le_exp (‖z‖^2/2)]
  unfold G
  rw [neg_div,Real.exp_neg,div_mul_eq_mul_div,div_le_iff₀ (by positivity),inv_mul_le_iff₀
    (Real.exp_pos _)]
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)

theorem G_linear (z : Euc d) : G z * ‖z‖ ≤ 2 :=
  (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖-1)] : ‖z‖ ≤ 1+‖z‖^2)
    (G_pos z).le).trans (G_bound z)

theorem lead_bound (x : Euc d) (i : Fin d) (y : Euc d) : |lead x i y| ≤ 2 := by
  rw [lead,axis_dot,abs_mul,abs_of_pos (G_pos _)]
  exact (mul_le_mul_of_nonneg_left (coord_le _ _) (G_pos _).le).trans (G_linear _)

theorem lead_deriv_bound (x : Euc d) (i : Fin d) (y : Euc d) :
    |fderiv ℝ (lead x i) y (axis i)| ≤ 2 := by
  rw [lead_deriv,abs_mul,abs_of_pos (G_pos _)]
  refine (mul_le_mul_of_nonneg_left ?_ (G_pos _).le).trans (G_bound _)
  have hi := pow_le_pow_left₀ (abs_nonneg _) (coord_le (x-y) i) 2
  rw [sq_abs] at hi
  exact abs_le.mpr ⟨by nlinarith,by linarith⟩

theorem lead_deriv_cont (x : Euc d) (i : Fin d) :
    Continuous (fun y => fderiv ℝ (lead x i) y (axis i)) := by
  simp_rw [lead_deriv]
  have := G_cont (d := d)
  fun_prop

theorem int_product {v w : Euc d → ℝ} (hv : Integrable v) (hw : Continuous w)
    (hb : ∀ y, |w y| ≤ 2) : Integrable (fun y => w y * v y) := by
  refine (hv.norm.const_mul 2).mono'
    (hw.aestronglyMeasurable.mul hv.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem int_coord {v : Euc d → ℝ} (hv : Trial v) (i : Fin d) :
    Integrable (fun y => fderiv ℝ v y (axis i)) := by
  simp_rw [grad_axis]
  have hc : Continuous (fun y => grad v y i) := by have := grad_cont hv; fun_prop
  exact hv.grad_int.norm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => coord_le _ _)

theorem ibp_point {v : Euc d → ℝ} (hv : Trial v) (x : Euc d) :
    (∫ y, G (x-y) * ⟪x-y,grad v y⟫) = -(∫ y, lapG (x-y) * v y) := by
  have hi (i : Fin d) := int_product hv.int (lead_deriv_cont x i) (lead_deriv_bound x i)
  have hj (i : Fin d) := int_product (int_coord hv i) (lead_diff x i).continuous (lead_bound x i)
  have he (i : Fin d) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi i) (hj i) (int_product hv.int (lead_diff x i).continuous (lead_bound x i))
    (fun _ _ => lead_diff x i _) (fun _ _ => hv.smooth.differentiable one_ne_zero _)
  have h1 (y : Euc d) : G (x-y) * ⟪x-y,grad v y⟫ =
      ∑ i, lead x i y * fderiv ℝ v y (axis i) := by
    rw [dot_sum]
    simp only [lead,axis_dot,grad_axis,Finset.mul_sum,mul_assoc]
  have h2 (y : Euc d) : lapG (x-y) * v y =
      ∑ i, fderiv ℝ (lead x i) y (axis i) * v y := by
    simp only [lead_deriv,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    unfold lapG
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    ring
  simp_rw [h1,h2]
  rw [integral_finsetSum _ (fun i _ => hj i), integral_finsetSum _ (fun i _ => hi i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => he i)

end Profile
end Drum
end
