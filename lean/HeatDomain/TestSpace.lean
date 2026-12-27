-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the ordinary smooth test space and its energy in the completed form.
module
public import HeatDomain.Trace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Set
open scoped Gradient

/-- Squared L² mass, integrated in ambient Lebesgue measure. -/
def mass (u : Space d → ℝ) : ℝ := ∫ x, (u x) ^ 2

/-- Sum of the squares of the Euclidean partial derivatives, integrated on the whole space. -/
def energy (u : Space d → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

/-- Real smooth functions with compact support contained in the open set. -/
def testFunctions (U : Set (Space d)) : Submodule ℝ (Space d → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩ =>
    ⟨ha.add hd, hb.add he, (tsupport_add _ _).trans (union_subset hc hf)⟩
  smul_mem' := fun c _ ⟨ha,hb,hc⟩ => ⟨contDiff_const.smul ha, hb.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hc⟩

def dirichletUpperBounds (U : Set (Space d)) (k : ℕ) : Set ℝ :=
  {m : ℝ | ∃ V : Submodule ℝ (Space d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- The (k + 1)-st variational eigenvalue. Only used for nonempty open U. -/
def eigenvalue (U : Set (Space d)) (k : ℕ) := sInf (dirichletUpperBounds U k)

open Classical in
def heatTrace (U : Set (Space d)) (t : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k, Real.exp (-t * eigenvalue U k)

open Classical in
def count (U : Set (Space d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k | eigenvalue U k ≤ E}

def asSmooth (h : RegularData U) (u : testFunctions U) : DomainSmoothCompact (𝓡 d) h.opens :=
  DomainSmoothCompact.mk ⟨u.val, u.property.1.contMDiff⟩ u.property.2.1 u.property.2.2

@[simp] theorem asSmooth_coe (h : RegularData U) (u : testFunctions U) :
    (asSmooth h u : Space d → ℝ) = u.val :=
  DomainSmoothCompact.coe_mk (I := 𝓡 d) (Ω := h.opens) ⟨u.val, u.property.1.contMDiff⟩
    u.property.2.1 u.property.2.2

@[simp] theorem asSmooth_apply (h : RegularData U) (u : testFunctions U) (x : Space d) :
    asSmooth h u x = u.val x := congrFun (asSmooth_coe h u) x

/-- Test functions in the spectral construction have the same underlying functions. -/
def testsEquiv (h : RegularData U) :
    testFunctions U ≃ₗ[ℝ] DomainSmoothCompact (𝓡 d) h.opens where
  toFun := asSmooth h
  invFun u := ⟨u, u.contMDiff.contDiff, u.hasCompactSupport, u.tsupport_subset⟩
  left_inv u := Subtype.ext (asSmooth_coe h u)
  right_inv u := DomainSmoothCompact.ext fun x => by simp
  map_add' u v := DomainSmoothCompact.ext fun x => by simp
  map_smul' c u := DomainSmoothCompact.ext fun x => by simp

def embedTests (h : RegularData U) : testFunctions U →ₗ[ℝ] DomainH10 (𝓡 d) h.opens :=
  DomainH10.ofSmoothCompact.comp (testsEquiv h).toLinearMap

theorem embedTests_dense (h : RegularData U) : DenseRange (embedTests h) := by
  refine DomainH10.denseRange_ofSmoothCompact.mono ?_
  rintro _ ⟨u,rfl⟩
  refine ⟨(testsEquiv h).symm u, ?_⟩
  simp [embedTests]

theorem mass_embed (h : RegularData U) (u : testFunctions U) :
    mass u.val = ‖DomainH10.toLpRestrict (𝓡 d) h.opens (embedTests h u)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, DomainH10.inner_toLpRestrict,
    ← DomainH10.massForm_apply]
  change _ = DomainH10.massForm (DomainH10.ofSmoothCompact (testsEquiv h u))
    (DomainH10.ofSmoothCompact (testsEquiv h u))
  rw [DomainH10.massForm_ofSmoothCompact, flat_volume]
  have he : (testsEquiv h u : Space d → ℝ) = u.val := asSmooth_coe h u
  rw [he]
  simp only [mass, sq]

theorem grad_sq (u : Space d → ℝ) (x : Space d) :
    (∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) =
      ⟪mgradient (𝓡 d) u x, mgradient (𝓡 d) u x⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, norm_mgradient_eq_norm_gradient_of_eq rfl,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_left, EuclideanSpace.basisFun_apply]

theorem energy_embed (h : RegularData U) (u : testFunctions U) :
    energy u.val = DomainH10.dirichletForm (embedTests h u) (embedTests h u) := by
  change _ = DomainH10.dirichletForm (DomainH10.ofSmoothCompact (testsEquiv h u))
    (DomainH10.ofSmoothCompact (testsEquiv h u))
  rw [DomainH10.dirichletForm_ofSmoothCompact, flat_volume]
  unfold energy
  have he : (testsEquiv h u : Space d → ℝ) = u.val := asSmooth_coe h u
  rw [he]
  exact integral_congr_ae (Eventually.of_forall (grad_sq u.val))

theorem mass_pos {u : Space d → ℝ} (hu : u ∈ testFunctions U) (hne : u ≠ 0) :
    0 < mass u := by
  have hc : Continuous u := hu.1.continuous
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  have hs : HasCompactSupport (fun x => u x ^ 2) := by
    simp_rw [sq]
    exact hu.2.1.mul_right (f' := u)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := x) (hc.pow 2)
    ((hc.pow 2).integrable_of_hasCompactSupport hs) (fun _ => sq_nonneg _) (pow_ne_zero _ hx)

end HeatDomain
