-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SharedEvolution
public import Drum.Proofs.HeatFacts
public import HeatDomain.Operators
public import HeatDomain.Locality

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier
variable {d : ℕ} {U : Set (Euc d)} {t : ℝ}

/-! Compare a weighted heat average to the tangent of the exponential.
This argument uses only finite-dimensional projections for the energy. -/

section
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J : X →L[ℝ] H} {B : X →L[ℝ] X →L[ℝ] ℝ}
  {b : HilbertBasis ℕ ℝ H} {u : ℕ → X} {eig : ℕ → ℝ}

lemma tangent (hsymm : ∀ x y : X, B x y = B y x)
    (hB : ∀ x : X, 0 ≤ B x x)
    (hJu : ∀ i, J (u i) = b i)
    (hweak : ∀ i (v : X), B (u i) v = eig i * ⟪b i, J v⟫)
    (v : X) (w : H) (r : ℝ) (ht : 0 < t)
    (hw : ∀ i, ⟪b i, w⟫ = Real.exp (-t * eig i) * ⟪b i, J v⟫) :
    Real.exp (-t * r) * ((1+t*r)*‖J v‖^2 - t*B v v) ≤ ⟪w,J v⟫ := by
  let c (i : ℕ) := ⟪b i,J v⟫
  have hm : HasSum (fun i => c i ^ 2) (‖J v‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine (b.hasSum_inner_mul_inner _ _).congr_fun fun i => ?_
    dsimp only [c]
    rw [real_inner_comm (b i) _, sq]
  have hg : HasSum (fun i => Real.exp (-t * eig i) * c i ^ 2) ⟪w,J v⟫ := by
    refine (b.hasSum_inner_mul_inner _ _).congr_fun fun i => ?_
    dsimp only [c]
    rw [real_inner_comm (b i) w, hw, sq]
    ring
  apply le_of_tendsto_of_tendsto ((hm.const_mul (1+t*r)).sub_const (t*B v v) |>.const_mul
    (Real.exp (-t*r))) hg
  refine Eventually.of_forall fun s => ?_
  let p : X := ∑ i ∈ s, c i • u i
  -- J p has the prescribed coefficients on s.
  have hcoeff (i : ℕ) (hi : i ∈ s) :
      ⟪b i, J p⟫ = c i := by
    simp only [p, map_sum, map_smul, hJu, _root_.inner_sum,
      real_inner_smul_right]
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [b.orthonormal.2 (Ne.symm hji), mul_zero])
      (fun h ↦ (h hi).elim),
      real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one]

  -- Expand in the second argument, using symmetry to
  -- apply the weak eigenvalue equation.
  have hBp (x : X) :
      B x p =
        ∑ i ∈ s, c i * (eig i * ⟪b i, J x⟫) := by
    dsimp only [p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hsymm x (u i), hweak i x]

  -- The residual is B-orthogonal to the projection.
  have hres : B (v - p) p = 0 := by
    rw [hBp]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_sub, inner_sub_right, hcoeff i hi]
    simp only [c, sub_self, mul_zero]

  -- Nonnegativity on v - p gives B v p ≤ B v v.
  have h := hB (v - p)
  rw [map_sub (B (v - p)), hres, sub_zero,
    hsymm (v - p) v, map_sub, hBp] at h


  have he : ∑ i ∈ s, eig i * c i ^ 2 ≤ B v v := by
    refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) (sub_nonneg.mp h)
    change eig i * c i ^ 2 = c i * (eig i * c i)
    ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left he ht.le) _) (Real.exp_pos _).le) ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*eig i+t*r))
    (Real.exp_pos (-t*r)).le
  rw [← Real.exp_add, show -t*r + (-t*eig i+t*r) = -t*eig i by ring] at he'
  convert mul_le_mul_of_nonneg_right he' (sq_nonneg (c i)) using 1
  ring

end
end HeatCore

end Drum
end
