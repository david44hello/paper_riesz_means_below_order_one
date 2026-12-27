-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialGeometry

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

def costI (S : Set (Euc d)) (I : Euc d → ℝ) :=
  (∫ ξ, I ((2 * π) • ξ) * ‖ceP S ξ‖^2) / (2 * π)^d

def density (d : ℕ) (S : Set (Plane d)) :=
  π * weylConst 0 d * vol S + 3 * costI S ceMinus + 9 * π/8 * costI S cePlus

theorem density_nn (hd : 2 ≤ d) (S : Set (Plane d)) : 0 ≤ density d S := by
  have h : 1 ≤ d-1 := by omega
  have h1 : 0 ≤ costI S ceMinus :=
    div_nonneg (integral_nonneg fun ξ => mul_nonneg (ceI_bounds h _ _).1 (sq_nonneg _))
      (by positivity)
  have h2 : 0 ≤ costI S cePlus :=
    div_nonneg (integral_nonneg fun ξ => mul_nonneg (ceI_bounds h _ _).1 (sq_nonneg _))
      (by positivity)
  have hw := weylConst_pos (le_refl (0:ℝ)) d
  have hv : 0 ≤ vol S := ENNReal.toReal_nonneg
  unfold density
  positivity

def SectionAverage : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (R : Direction d) (U : Set (Euc d)), IsOpen U → Bornology.IsBounded U →
    Integrable (fun t => density d (sectionAt R U t)) ∧
    (∫ t, density d (sectionAt R U t)) =
      π * weylConst 0 d * (vol U + weighted U (coords R (1,0)) 1)

def compactTest (v : Euc d → ℝ) := v ∈ testFunctions (univ : Set (Euc d))

/-- Model of the free multipliers on smooth transverse test functions.
No boundedness of D or N is assumed. Their values off the test domain
are irrelevant. -/
structure Multipliers (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  L : Free H
  lift : (Plane d → ℝ) →ₗ[ℝ] H
  D : H →ₗ[ℝ] H
  N : H →ₗ[ℝ] H
  norm : ∀ u, compactTest u → ‖lift u‖^2 = mass u
  symbol : ∀ u, compactTest u → ‖L.F (lift u)‖^2 - L.high (lift u) = mass u - energy u
  high : ∀ u, compactTest u → L.high (lift u) = ‖D (lift u)‖^2
  quarter : ∀ u v, compactTest u → compactTest v →
    ⟪N (lift u),N (lift v)⟫ = ⟪L.P.M (lift u),D (lift v)⟫

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fourier realization on a single bounded open section. The price
and signs are fixed by the kernel integrals in the paper. -/
structure Realizes (W : Multipliers d H) (S : Set (Plane d)) where
  J : Slab W.L
  exterior : ∀ k (u : Fin k → Plane d → ℝ), (∀ i, compactTest (u i)) →
    Short (fun i => W.N (W.lift (u i))) → ∑ i, ‖J.CM (W.lift (u i))‖^2 ≤ J.plus
  support : ∀ u ∈ testFunctions S, W.lift u ∈ J.support
  tr : J.tr = π * weylConst 0 d * vol S
  minus : J.minus = costI S ceMinus
  plus : J.plus = costI S cePlus

def FourierSections : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (W : Multipliers d H), ∀ S, IsOpen S → Bornology.IsBounded S → Nonempty (Realizes W S)

theorem Realizes.price {W : Multipliers d H} {S : Set (Plane d)} (A : Realizes W S) :
    A.J.price = density d S := by
  rw [Slab.price,Slab.speed,A.tr,A.minus,A.plus,density]

def mean {X : Type} [AddCommGroup X] [Module ℝ X] (u v : X) := (1/2:ℝ) • (u+v)

theorem lift_mean (W : Multipliers d H) (u v : Plane d → ℝ) :
    W.lift (mean u v) = mid (W.lift u) (W.lift v) := by simp [mean,mid]

theorem quarter_diff (W : Multipliers d H) (u v : Plane d → ℝ)
    (hu : compactTest u) (hv : compactTest v) :
    ‖W.N (W.lift v)‖^2 - ‖W.N (W.lift u)‖^2 =
      2 * ⟪W.L.P.M (W.lift v - W.lift u), W.D (mid (W.lift u) (W.lift v))⟫ := by
  have h1 : compactTest (v-u) := (testFunctions _).sub_mem hv hu
  have h2 : compactTest (mean u v) :=
    (testFunctions _).smul_mem _ ((testFunctions _).add_mem hu hv)
  have hc := W.quarter (v-u) (mean u v) h1 h2
  rw [map_sub, lift_mean] at hc
  rw [← hc,map_sub,← map_mid,mid,real_inner_smul_right,inner_sub_left,
    inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (W.N (W.lift v))]
  ring

def localQ (h : ℝ) (u v : Euc d → ℝ) :=
  mass (v-u) / h - h * (mass (mean u v) - energy (mean u v))

/-- A grid fine enough for the negative subspace, with room in the
representative section for both endpoint traces. -/
structure Mesh (R : Direction d) (U : Set (Euc d)) (V : TrialSpace d) where
  n : ℕ
  a : ℝ
  h : ℝ
  pos : 0 < h
  first : ∀ v : V, slice R (tick a h 0) v = 0
  last : ∀ v : V, slice R (tick a h n) v = 0
  margin : ∀ i : Fin n, ∀ t ∈ Ioc (tick a h i) (tick a h (i.val+1)), ∀ v : V,
    slice R (tick a h i) v ∈ testFunctions (sectionAt R U t) ∧
    slice R (tick a h (i.val+1)) v ∈ testFunctions (sectionAt R U t)
  strict : ∀ v : V, v ≠ 0 →
    (∑ i : Fin n, localQ h (slice R (tick a h i) v) (slice R (tick a h (i.val+1)) v)) < 0

def MeshApproximation : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (R : Direction d) (U : Set (Euc d)), IsOpen U →
  Bornology.IsBounded U → ∀ V : TrialSpace d, 0 < Module.finrank ℝ V →
    V ≤ testFunctions U → Strict V → Nonempty (Mesh R U V)

end Axial
end Drum
end
