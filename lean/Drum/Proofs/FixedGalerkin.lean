-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### A finite-dimensional variational spectral representation

The finite problems produce positive atomic measures. Only linear
algebra on finite-dimensional spaces is needed here. -/

section Galerkin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem diagonal_pair (M B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hm : ∀ x y, M x y = M y x) (hp : ∀ x, 0 ≤ M x x)
    (hd : ∀ x, M x x = 0 → x = 0)
    (hb : ∀ x y, B x y = B y x) :
    ∃ n : ℕ, ∃ v : Fin n → E,
      (∀ x, ∃ a : Fin n → ℝ, ∑ i, a i • v i = x) ∧
      (∀ i j, M (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j, B (v i) (v j) = if i = j then B (v i) (v i) else 0) := by
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => M x y
      conj_inner_symm := fun x y => by simpa using hm y x
      re_inner_nonneg := hp
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := hd }
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := E)
  let := InnerProductSpace.ofCore c.toCore
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A : E →ₗ[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearMap.comp
      ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap.comp B)
  have he (x y : E) : ⟪A x, y⟫ = B x y := by
    exact InnerProductSpace.toDual_symm_apply (y := (B x).toContinuousLinearMap)
  have hs : A.IsSymmetric := by
    intro x y
    rw [he, real_inner_comm, he, hb]
  let v := hs.eigenvectorBasis rfl
  have ho : ∀ i j, ⟪v i, v j⟫ = if i = j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp v.orthonormal
  refine ⟨Module.finrank ℝ E, v, fun x => ⟨_, v.sum_repr x⟩, ho, fun i j => ?_⟩
  by_cases hij : i = j
  · simp [hij]
  rw [ite_eq_right hij, ← he, show A (v i) = _ from hs.apply_eigenvectorBasis rfl i,
    real_inner_smul_left, ho, ite_eq_right hij, mul_zero]

/-- The gain from minimizing the quadratic cost on E is a finite positive
linear combination of the scalar resolvents. -/
theorem finite_gain (M B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ)
    (hm : ∀ x y, M x y = M y x) (hp : ∀ x, 0 ≤ M x x)
    (hd : ∀ x, M x x = 0 → x = 0)
    (hb : ∀ x y, B x y = B y x) (hq : ∀ x, 0 ≤ B x x) :
    ∃ n : ℕ, ∃ w e : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ e i) ∧
      ∀ s : ℝ, 0 ≤ s →
        IsGreatest (Set.range fun x : E => 2 * L x - M x x - s * B x x)
          (∑ i, w i / (1 + s * e i)) := by
  obtain ⟨n, v, hspan, hM, hB⟩ := diagonal_pair M B hm hp hd hb
  let e (i) := B (v i) (v i)
  refine ⟨n, fun i => (L (v i)) ^ 2, e, fun _ => sq_nonneg _, fun _ => hq _, ?_⟩
  intro s hs
  let Q := M + s • B
  have hsym (x y) : Q x y = Q y x := by
    change M x y + s * B x y = M y x + s * B y x
    rw [hm, hb]
  have hnn (x) : 0 ≤ Q x x := add_nonneg (hp _) (mul_nonneg hs (hq _))
  let a (i) := L (v i) / (1 + s * e i)
  let u := ∑ i, a i • v i
  have he (i) : 0 < 1 + s * e i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (hq _))
  have heq (i) : Q (v i) u = L (v i) := by
    unfold u
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul]
      change a i * (M (v i) (v i) + s * B (v i) (v i)) = _
      rw [hM, ite_eq_left rfl]
      exact div_mul_cancel₀ _ (he i).ne'
    · intro j _ hji
      rw [map_smul]
      change a j * (M (v i) (v j) + s * B (v i) (v j)) = 0
      simp [hM, hB, Ne.symm hji]
    · simp
  have hu (x) : Q u x = L x := by
    obtain ⟨c, rfl⟩ := hspan x
    rw [map_sum (Q u), map_sum L]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hsym, heq]
  have hv : L u = ∑ i, L (v i) ^ 2 / (1 + s * e i) := by
    rw [show u = ∑ i, a i • v i from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    unfold a
    ring
  rw [← hv]
  constructor
  · refine ⟨u, ?_⟩
    have he' : M u u + s * B u u = L u := hu u
    linarith
  · rintro _ ⟨x, rfl⟩
    have h := hnn (x - u)
    rw [map_sub Q, LinearMap.sub_apply, map_sub (Q x), map_sub (Q u), hsym x u, hu, hu] at h
    change 0 ≤ M x x + s * B x x - L x - (L x - L u) at h
    linarith

end Galerkin

end Fixed
end Drum
end
