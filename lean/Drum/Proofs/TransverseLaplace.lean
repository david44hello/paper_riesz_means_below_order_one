-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseCauchy
public import Drum.Proofs.TransverseRank

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {f : Vec m}

def damp (f u : Vec m) (r : ℝ) : Vec m := fun i => u i * exp (-(f i * r))

def moment (f u : Vec m) (a : ℝ) := ∑ i, u i ^ 2 * ((1 / (2 * f i)) ^ a * Gamma a)

def wt (f u : Vec m) (a r : ℝ) := r ^ (a - 1) * len2 (damp f u r)

private theorem laplace_int {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun r => r ^ (a - 1) * exp (-(p * r))) (Ioi 0) := by
  by_contra h
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hp
  rw [integral_undef h] at he
  exact (show 0 < (1 / p) ^ a * Gamma a by positivity).ne he

private theorem exp_int {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun r => exp (-(p * r))) (Ioi 0) := by
  simpa only [sub_self, Real.rpow_zero, one_mul] using laplace_int zero_lt_one hp

private theorem exp_integral {p : ℝ} (hp : 0 < p) :
    (∫ r in Ioi (0 : ℝ), exp (-(p * r))) = 1 / p := by
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hp

private theorem wt_eq (f u : Vec m) (a r : ℝ) : wt f u a r =
    ∑ i, u i ^ 2 * (r ^ (a - 1) * exp (-(2 * f i * r))) := by
  unfold wt len2 damp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, pow_two (exp _), ← Real.exp_add,
    show -(f i * r) + -(f i * r) = -(2 * f i * r) by ring]
  ring

theorem weight_integral (hf : ∀ i, 0 < f i) (u : Vec m) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (wt f u a) (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), wt f u a r) = moment f u a := by
  have hi (i : Fin m) : IntegrableOn
      (fun r => u i ^ 2 * (r ^ (a - 1) * exp (-(2 * f i * r)))) (Ioi 0) :=
    (laplace_int ha (mul_pos (by norm_num) (hf i))).const_mul _
  constructor
  · rw [show wt f u a = _ from funext (wt_eq f u a)]
    exact integrable_finsetSum _ fun i _ => hi i
  · simp_rw [wt_eq]
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (mul_pos (by norm_num) (hf i))]

private theorem wt_mem (hf : ∀ i, 0 < f i) (u : Vec m) {a : ℝ} (ha : 0 < a) :
    MemLp (fun r => √(wt f u a r)) 2 (volume.restrict (Ioi 0)) ∧
    (∫ r in Ioi (0 : ℝ), √(wt f u a r) ^ 2) = moment f u a := by
  obtain ⟨hi, he⟩ := weight_integral hf u ha
  have hh : (fun r => √(wt f u a r) ^ 2) =ᵐ[volume.restrict (Ioi 0)] wt f u a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (len2_nonneg _))
  exact ⟨(memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr
    (hi.congr hh.symm), (integral_congr_ae hh).trans he⟩

def laplace (f u v : Vec m) : Mat m :=
  Matrix.of fun i j => u i * v j / (f i + f j)

private theorem laplace_avg (hf : ∀ i, 0 < f i) (u v : Vec m) :
    let F := fun r => Matrix.vecMulVec (damp f u r) (damp f v r)
    Entries (volume.restrict (Ioi (0 : ℝ))) F ∧
    avg (volume.restrict (Ioi (0 : ℝ))) F = laplace f u v := by
  let F := fun r => Matrix.vecMulVec (damp f u r) (damp f v r)
  have he (i j : Fin m) : (fun r => F r i j) =
      (fun r => (u i * v j) * exp (-((f i + f j) * r))) := by
    ext r
    simp only [F, Matrix.vecMulVec_apply, damp]
    rw [mul_mul_mul_comm, ← Real.exp_add, show -(f i * r) + -(f j * r) = -((f i + f j) * r) by ring]
  constructor
  · intro i j
    change Integrable (fun r => F r i j) _
    rw [he]
    exact (exp_int (add_pos (hf i) (hf j))).const_mul _
  · ext i j
    change (∫ r in Ioi (0 : ℝ), F r i j) = _
    rw [he, integral_const_mul, exp_integral (add_pos (hf i) (hf j))]
    simp [laplace, div_eq_mul_inv]

/-- The weighted Cauchy estimate. With a = 1/2, b = 3/2 this uses r^(-1/2)
on the inverse-frequency row and r^(1/2) on the frequency row. -/
theorem laplace_bound (hf : ∀ i, 0 < f i) (u v : Vec m)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2) :
    DiagBound (laplace f u v) (√(moment f u a) * √(moment f v b)) := by
  obtain ⟨hi, he⟩ := laplace_avg hf u v
  obtain ⟨hu, hu'⟩ := wt_mem hf u ha
  obtain ⟨hv, hv'⟩ := wt_mem hf v hb
  have hc := integral_cauchy hu hv (Eventually.of_forall fun r => Real.sqrt_nonneg _)
    (Eventually.of_forall fun r => Real.sqrt_nonneg _)
  rw [hu', hv'] at hc
  rw [← he]
  refine DiagBound.mono (DiagBound.integral hi
    (show Integrable (fun r => √(wt f u a r) * √(wt f v b r))
      (volume.restrict (Ioi 0)) from hu.integrable_mul hv) ?_) hc
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  have h := Real.rpow_nonneg hr.le (a - 1)
  have h' := Real.rpow_nonneg hr.le (b - 1)
  refine (rank_one (damp f u r) (damp f v r)).mono ?_
  unfold wt
  rw [Real.sqrt_mul h, Real.sqrt_mul h', mul_mul_mul_comm (√(r ^ (a - 1))),
    ← Real.sqrt_mul h, ← Real.rpow_add hr, show a - 1 + (b - 1) = 0 by linarith,
    Real.rpow_zero, Real.sqrt_one, one_mul]

end Transverse
end Drum
end
