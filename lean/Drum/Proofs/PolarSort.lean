-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RearrangeDefs
public import Drum.Proofs.PolarGeometry

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Rearrange
variable {d : ℕ}

namespace Polar

namespace Mirror

variable (S : Mirror d) (g : Euc d → ℝ)

/-- The larger value goes to the side of the mirror containing zero. -/
def sort (x : Euc d) : ℝ :=
  if ‖x‖ ≤ ‖S.σ x‖ then max (g x) (g (S.σ x)) else min (g x) (g (S.σ x))

theorem sort_near {x : Euc d} (hx : ‖x‖ ≤ ‖S.σ x‖) :
    S.sort g x = max (g x) (g (S.σ x)) ∧
    S.sort g (S.σ x) = min (g x) (g (S.σ x)) := by
  refine ⟨ite_eq_left hx, ?_⟩
  rcases hx.eq_or_lt with he | hl
  · rw [S.tie x he, sort, S.tie x he, ite_eq_left le_rfl, max_self, min_self]
  · rw [sort, S.inv x, ite_eq_right hl.not_ge, min_comm]

theorem sort_perm (x : Euc d) :
    (S.sort g x = g x ∧ S.sort g (S.σ x) = g (S.σ x)) ∨
    (S.sort g x = g (S.σ x) ∧ S.sort g (S.σ x) = g x) := by
  have aux (z : Euc d) (hz : ‖z‖ ≤ ‖S.σ z‖) :
      (S.sort g z = g z ∧ S.sort g (S.σ z) = g (S.σ z)) ∨
      (S.sort g z = g (S.σ z) ∧ S.sort g (S.σ z) = g z) := by
    rw [(S.sort_near g hz).1, (S.sort_near g hz).2]
    rcases le_total (g z) (g (S.σ z)) with h | h
    · exact .inr ⟨max_eq_right h, min_eq_left h⟩
    · exact .inl ⟨max_eq_left h, min_eq_right h⟩
  rcases le_total ‖x‖ ‖S.σ x‖ with h | h
  · exact aux x h
  · have hh := aux (S.σ x) (by rwa [S.inv x])
    rw [S.inv x] at hh
    exact hh.imp And.symm And.symm

theorem sort_nonneg (hg : ∀ z, 0 ≤ g z) (x : Euc d) : 0 ≤ S.sort g x := by
  rcases S.sort_perm g x with h | h <;> rw [h.1] <;> apply hg

theorem sort_off {R : ℝ} (hg : ∀ z, 0 ≤ g z) (ho : ∀ z, R ≤ ‖z‖ → g z = 0)
    (x : Euc d) (hx : R ≤ ‖x‖) : S.sort g x = 0 := by
  rw [sort, ho x hx]
  split
  next h => rw [ho _ (hx.trans h), max_self]
  next => exact min_eq_left (hg _)

theorem sort_lip {L : ℝ≥0} (hg : LipschitzWith L g) : LipschitzWith L (S.sort g) := by
  have hr : LipschitzWith L (g ∘ S.σ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Function.comp_apply, S.iso.dist_eq] using hg.dist_le_mul (S.σ x) (S.σ y)
  have mixed (x y : Euc d) (hx : ‖x‖ ≤ ‖S.σ x‖) (hy : ‖S.σ y‖ ≤ ‖y‖) :
      dist (S.sort g x) (S.sort g y) ≤ L * dist x y := by
    have h₁ := S.closer x (S.σ y) hx (by rwa [S.inv y])
    rw [S.inv y] at h₁
    have h₂ : dist (S.σ x) y ≤ dist x y := by
      rw [← S.inv y, S.iso.dist_eq, S.inv y]
      exact h₁
    rcases S.sort_perm g x with hx' | hx' <;>
      rcases S.sort_perm g y with hy' | hy' <;> rw [hx'.1, hy'.1]
    · exact hg.dist_le_mul x y
    · exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h₁ L.coe_nonneg)
    · exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)
    · rw [← S.iso.dist_eq x y]
      exact hg.dist_le_mul _ _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : ‖x‖ ≤ ‖S.σ x‖ <;> by_cases hy : ‖y‖ ≤ ‖S.σ y‖
  · simpa only [sort, ite_eq_left hx, ite_eq_left hy, Function.comp_apply, max_self] using
      (hg.max hr).dist_le_mul x y
  · exact mixed x y hx (le_of_not_ge hy)
  · rw [dist_comm, dist_comm x y]
    exact mixed y x hy (le_of_not_ge hx)
  · simpa only [sort, ite_eq_right hx, ite_eq_right hy, Function.comp_apply, max_self] using
      (hg.min hr).dist_le_mul x y

end Mirror

end Polar

end Rearrange
end Drum
end
