-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RearrangeDefs

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Rearrange
variable {d : ℕ}

namespace Polar

/-- Reflection in a plane with the origin strictly on one side. The norm
comparison identifies the side containing the origin, including the plane. -/
structure Mirror (d : ℕ) where
  σ : Euc d → Euc d
  inv : Function.Involutive σ
  iso : Isometry σ
  mp : MeasurePreserving σ volume volume
  tie : ∀ x, ‖x‖ = ‖σ x‖ → σ x = x
  closer : ∀ x y, ‖x‖ ≤ ‖σ x‖ → ‖y‖ ≤ ‖σ y‖ → dist x y ≤ dist x (σ y)

/-- The perpendicular bisector of p and q. We use the unnormalised signed
coordinate t, whose product at x and y determines the change of squared distance. -/
theorem bisector {p q : Euc d} (hpq : ‖p‖ < ‖q‖) :
    ∃ S : Mirror d, S.σ p = q := by
  let v := q - p
  let k := ‖v‖ ^ 2
  let a := ‖q‖ ^ 2 - ‖p‖ ^ 2
  let t : Euc d → ℝ := fun z => a - 2 * ⟪v, z⟫
  let σ : Euc d → Euc d := fun z => z + (t z / k) • v
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hpq.ne (congrArg norm h.symm))
  have hk : 0 < k := pow_pos (norm_pos_iff.mpr hv) _
  have ha : 0 < a := sub_pos.mpr (pow_lt_pow_left₀ hpq (norm_nonneg _) (by decide))
  have htk (z : Euc d) : t z / k * k = t z := div_mul_cancel₀ _ hk.ne'
  have ht (z : Euc d) : t (σ z) = -t z := by
    change a - 2 * ⟪v, z + (t z / k) • v⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, htk z]
    dsimp [t]
    ring
  have hσ : Function.Involutive σ := by
    intro z
    change z + (t z / k) • v + (t (σ z) / k) • v = z
    rw [ht, neg_div, neg_smul, add_neg_cancel_right]
  have hmp : MeasurePreserving σ volume volume := by
    let A := (ℝ ∙ v)ᗮ.reflection
    have heq : σ = (fun z => (a / k) • v + z) ∘ A := by
      funext z
      dsimp [σ, A, t]
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul, ← add_smul]
      rw [sub_div, mul_div_assoc, two_mul, sub_smul]
      abel
    rw [heq]
    exact (measurePreserving_add_left volume _).comp A.measurePreserving
  have hd (x y : Euc d) :
      dist x (σ y) ^ 2 = dist x y ^ 2 + (t y / k) * t x := by
    change dist x (y + (t y / k) • v) ^ 2 = _
    rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, dist_eq_norm,
      real_inner_smul_right, real_inner_comm v (x - y), inner_sub_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hky : (t y / k) ^ 2 * ‖v‖ ^ 2 = (t y / k) * (a - 2 * ⟪v, y⟫) := by
      rw [pow_two (t y / k), mul_assoc, htk]
    rw [hky]
    dsimp [t]
    ring
  have hi : Isometry σ := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hd, dist_comm (σ x) y, hd, ht, dist_comm y x]
    ring
  have hn (x : Euc d) : ‖σ x‖ ^ 2 = ‖x‖ ^ 2 + (t x / k) * a := by
    simpa [show t 0 = a by simp [t]] using hd 0 x
  have hside (x : Euc d) (hx : ‖x‖ ≤ ‖σ x‖) : 0 ≤ t x := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [hn, le_add_iff_nonneg_right] at h
    rw [← htk x]
    exact mul_nonneg (nonneg_of_mul_nonneg_left h ha) hk.le
  have hfix (x : Euc d) (hx : ‖x‖ = ‖σ x‖) : σ x = x := by
    have h := hn x
    rw [← hx, eq_comm, add_eq_left, mul_eq_zero] at h
    change x + (t x / k) • v = x
    rw [h.resolve_right ha.ne', zero_smul, add_zero]
  have hclose (x y : Euc d) (hx : ‖x‖ ≤ ‖σ x‖) (hy : ‖y‖ ≤ ‖σ y‖) :
      dist x y ≤ dist x (σ y) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [hd]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (hside y hy) hk.le) (hside x hx))
  refine ⟨⟨σ, hσ, hi, hmp, hfix, hclose⟩, ?_⟩
  have htp : t p = k := by
    dsimp [t, v, a, k]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  change p + (t p / k) • v = q
  rw [htp, div_self hk.ne', one_smul]
  exact add_sub_cancel _ _

end Polar

end Rearrange
end Drum
end
