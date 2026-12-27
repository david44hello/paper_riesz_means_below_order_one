-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialPhase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {V H G Y : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {n : ℕ}

/-- M is the exterior projection, F the hemisphere multiplier and
S its nonnegative square root. The exterior energy may be unbounded. -/
structure Free (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  P : Exterior H
  F : H →ₗ[ℝ] H
  S : H →ₗ[ℝ] H
  symm : ∀ u v, ⟪S u,v⟫ = ⟪u,S v⟫
  square : ∀ u v, ⟪S u,S v⟫ = ⟪F u,v⟫
  kill : ∀ u, F (P.M u) = 0
  kill' : ∀ u, P.M (F u) = 0
  high : H → ℝ
  high_nn : ∀ u, 0 ≤ high u

def comm (L : Free H) (χ : Exterior H) : H →ₗ[ℝ] H :=
  L.F.comp χ.M - χ.M.comp L.F

/-- The interval data include the weighted commutator on the interior
input. The same M and S act on each side of every cut. -/
structure Slab (L : Free H) where
  χ : Exterior H
  inside : H →ₗ[ℝ] H
  outside : H →ₗ[ℝ] H
  column : ∀ u, inside u + outside u = comm L χ (u - L.P.M u)
  outer : ∀ u, L.P.M (comm L χ u) = outside u
  tr : ℝ
  cross : ℝ
  minus : ℝ
  plus : ℝ
  traceHS : SquareBound (χ.M.comp L.S) tr
  crossHS : SquareBound (L.P.M.comp (χ.M.comp L.S)) cross
  outsideHS : FrameBound L.S outside cross
  insideHS : FrameBound L.S inside (minus - cross)

namespace Slab
variable {L : Free H} (J : Slab L)

def T := J.χ.M.comp L.F
def CM := (comm L J.χ).comp L.P.M
def support : Submodule ℝ H := LinearMap.ker (J.χ.M - LinearMap.id)
def modified (u : H) :=
  ‖L.F u‖^2 - 1/3 * L.high u - 3/2 * ‖J.CM u‖^2

theorem mem {u : H} : u ∈ J.support ↔ J.χ.M u = u := by
  simp only [support,LinearMap.mem_ker,LinearMap.sub_apply, LinearMap.id_apply,sub_eq_zero]

theorem T_mem (u : H) : J.T u ∈ J.support := J.mem.mpr (J.χ.idem _)

theorem T_inner {u : H} (hu : u ∈ J.support) : ⟪u,J.T u⟫ = ‖L.S u‖^2 := by
  change ⟪u,J.χ.M (L.F u)⟫ = _
  rw [← J.χ.symm,J.mem.mp hu,real_inner_comm,← L.square,real_inner_self_eq_norm_sq]

theorem square_T (u : H) : ⟪L.S u,L.S (J.T u)⟫ = ‖J.T u‖^2 :=
  (L.square _ _).trans (J.χ.inner_M _)

theorem comm_norm {u : H} (hu : u ∈ J.support) :
    ‖L.F u‖^2 = ‖J.T u‖^2 + ‖comm L J.χ u‖^2 := by
  change _ = ‖J.χ.M (L.F u)‖^2 + ‖L.F (J.χ.M u) - J.χ.M (L.F u)‖^2
  rw [J.mem.mp hu,norm_sub_sq_real,J.χ.inner_M]
  ring

theorem comm_split (u : H) :
    ‖comm L J.χ u‖^2 = ‖J.outside u‖^2 + ‖J.inside u + J.CM u‖^2 := by
  have hp := L.P.inner_M (comm L J.χ u)
  have he : J.inside u + J.CM u = comm L J.χ u - L.P.M (comm L J.χ u) := by
    rw [J.outer]
    have hc := J.column u
    rw [map_sub] at hc
    change J.inside u + comm L J.χ (L.P.M u) = _
    rw [← sub_add_cancel (comm L J.χ u) (comm L J.χ (L.P.M u)), ← hc]
    abel
  rw [he,← J.outer,norm_sub_sq_real,hp]
  ring

theorem young (a b : H) : ‖a+b‖^2 ≤ 3*‖a‖^2 + 3/2*‖b‖^2 := by
  have h := sq_nonneg ‖(2:ℝ) • a - b‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    real_inner_smul_left] at h
  rw [norm_add_sq_real]
  linarith

theorem modified_le {u : H} (hu : u ∈ J.support) :
    J.modified u ≤ ‖J.T u‖^2 + ‖J.outside u‖^2 + 3 * ‖J.inside u‖^2 := by
  rw [modified,J.comm_norm hu,J.comm_split]
  linarith [young (J.inside u) (J.CM u), L.high_nn u]

theorem adjoint {u : H} (hu : u ∈ J.support) (z : H) :
    ⟪L.S u,z⟫ = ⟪u,(J.χ.M.comp L.S) z⟫ := by
  rw [L.symm,LinearMap.comp_apply,← J.χ.symm,J.mem.mp hu]

def speed := J.tr + 3 * J.minus
def price := J.speed + 9 * π / 8 * J.plus

end Slab

end Axial
end Drum
end
