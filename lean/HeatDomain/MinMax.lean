-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Prove min-max bounds for an arbitrary dense form core by finite-dimensional perturbation.
module
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open Metric Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HeatDomain
section LowerMinMax

variable {X H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J : X →L[ℝ] H}
  {B : X →L[ℝ] X →L[ℝ] ℝ}
  {b : HilbertBasis ℕ ℝ H}
  {u : ℕ → X} {eig : ℕ → ℝ}

variable (hsymm : ∀ x y : X, B x y = B y x)
  (hB : ∀ x : X, 0 ≤ B x x)
  (hmono : Monotone eig)
  (hJu : ∀ i, J (u i) = b i)
  (hweak : ∀ i (v : X),
    B (u i) v = eig i * ⟪b i, J v⟫_ℝ)

include hsymm hB hmono hJu hweak

/-- Lower form bound on the orthogonal complement of the
first `k` eigenvectors. -/
theorem eig_mul_norm_sq_le_form_of_orthogonal
    (k : ℕ) (v : X)
    (horth : ∀ i < k, ⟪b i, J v⟫_ℝ = 0) :
    eig k * ‖J v‖ ^ 2 ≤ B v v := by
  let c : ℕ → ℝ := fun i ↦ ⟪b i, J v⟫_ℝ

  have hfin (s : Finset ℕ) :
      ∑ i ∈ s, eig k * c i ^ 2 ≤ B v v := by
    let p : X := ∑ i ∈ s, c i • u i

    -- J p has the prescribed coefficients on s.
    have hcoeff (i : ℕ) (hi : i ∈ s) :
        ⟪b i, J p⟫_ℝ = c i := by
      simp only [p, map_sum, map_smul, hJu, inner_sum,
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
          ∑ i ∈ s, c i * (eig i * ⟪b i, J x⟫_ℝ) := by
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

    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (sub_nonneg.mp h)
    change eig k * c i ^ 2 ≤ c i * (eig i * c i)
    rw [mul_left_comm (c i) (eig i) (c i), ← sq]
    rcases lt_or_ge i k with hi | hi
    · have hc : c i = 0 := horth i hi
      simp [hc]
    · exact mul_le_mul_of_nonneg_right
        (hmono hi) (sq_nonneg _)

  -- Parseval in the ambient Hilbert space.
  have hparseval : HasSum (fun i ↦ c i ^ 2) (‖J v‖ ^ 2) := by
    have h := (b.hasSum_repr (J v)).mapL (innerSL ℝ (J v))
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i ↦ ?_
    simp only [c, innerSL_apply_apply, real_inner_smul_right,
      HilbertBasis.repr_apply_apply,
      real_inner_comm (J v) (b i), sq]

  have hscaled :
      HasSum (fun i ↦ eig k * c i ^ 2)
        (eig k * ‖J v‖ ^ 2) := by
    simpa only [smul_eq_mul] using
      hparseval.const_smul (eig k)

  exact le_of_tendsto' hscaled hfin

/-- Every trial space of dimension k + 1 contains a nonzero
vector satisfying the lower form bound. -/
theorem exists_form_lower_of_finrank
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {k : ℕ} (T : Y →ₗ[ℝ] X)
    (hdim : Module.finrank ℝ Y = k + 1) :
    ∃ y : Y, y ≠ 0 ∧
      eig k * ‖J (T y)‖ ^ 2 ≤ B (T y) (T y) := by
  let F : X →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun i : Fin k ↦
      ((innerSL ℝ (b i.val)).comp J).toLinearMap
  let G : Y →ₗ[ℝ] (Fin k → ℝ) := F.comp T

  have hker : ∃ y ∈ LinearMap.ker G, y ≠ 0 := by
    by_contra htriv
    have hinj : Function.Injective G := by
      refine LinearMap.ker_eq_bot.mp ?_
      refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
      by_contra hy0
      exact htriv ⟨y, hy, hy0⟩

    -- Recover finite dimensionality from the hypothetical
    -- injection into the finite-dimensional coordinate space.
    let : FiniteDimensional ℝ Y :=
      Module.Finite.of_injective G hinj

    have hrk := LinearMap.finrank_range_add_finrank_ker G
    have hrg : Module.finrank ℝ (LinearMap.range G) ≤ k :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have : Nontrivial (LinearMap.ker G) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

    obtain ⟨⟨y, hy⟩, hy0⟩ :=
      exists_ne (0 : LinearMap.ker G)
    exact htriv ⟨y, hy, fun he ↦ hy0 (Subtype.ext he)⟩

  obtain ⟨y, hy, hy0⟩ := hker
  refine ⟨y, hy0,
    eig_mul_norm_sq_le_form_of_orthogonal
      hsymm hB hmono hJu hweak k (T y) ?_⟩

  intro i hi
  simpa only [G, LinearMap.comp_apply, F, LinearMap.pi_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Pi.zero_apply] using
    congrFun (LinearMap.mem_ker.mp hy) ⟨i, hi⟩


end LowerMinMax
section UpperMinMax
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- A strictly positive finite-dimensional family can be
transferred through a dense-range linear map. -/
private theorem exists_pos_subspace_of_denseRange
    {n : ℕ}
    (D : T →ₗ[ℝ] X) (hD : DenseRange D)
    (A : X →L[ℝ] X →L[ℝ] ℝ)
    (p : Fin n → X)
    (hp : ∀ c : Fin n → ℝ, c ≠ 0 →
      0 < A (∑ i, c i • p i) (∑ i, c i • p i)) :
    ∃ V : Submodule ℝ T,
      FiniteDimensional ℝ V ∧
      Module.finrank ℝ V = n ∧
      ∀ v ∈ V, 0 ≤ A (D v) (D v) := by
  classical
  let S := sphere (0 : Fin n → ℝ) 1
  let F : (Fin n → X) × (Fin n → ℝ) → X :=
    fun z ↦ ∑ i, z.2 i • z.1 i
  let W : Set ((Fin n → X) × (Fin n → ℝ)) :=
    {z | 0 < A (F z) (F z)}

  have hF : Continuous F := by
    dsimp only [F]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    fun_prop

  have hW : IsOpen W :=
    isOpen_lt continuous_const
      ((A.continuous.comp hF).clm_apply hF)

  have hS : IsCompact S := isCompact_sphere _ _

  have hsub : ({p} : Set (Fin n → X)) ×ˢ S ⊆ W := by
    rintro ⟨q, c⟩ ⟨hq, hc⟩
    change q = p at hq
    subst q
    have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
    have hc0 : c ≠ 0 := by
      intro he
      rw [he, norm_zero] at hc1
      exact zero_ne_one hc1
    exact hp c hc0

  -- One neighborhood works for every unit coefficient vector.
  obtain ⟨U, R, hU, _, hpU, hSR, hUR⟩ :=
    generalized_tube_lemma isCompact_singleton hS hW hsub

  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hU p (hpU (by simp))

  have happ (i : Fin n) :
      ∃ t : T, dist (D t) (p i) < ε := by
    simpa only [dist_comm] using
      Metric.denseRange_iff.mp hD (p i) ε hε

  choose v hv using happ
  let y : Fin n → X := fun i ↦ D (v i)

  have hy : y ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact hv

  -- Homogeneity extends strict positivity off the sphere.
  have hpos (c : Fin n → ℝ) (hc : c ≠ 0) :
      0 < A (D (∑ i, c i • v i))
        (D (∑ i, c i • v i)) := by
    let a := ‖c‖⁻¹
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have ha : 0 < a := inv_pos.mpr hn

    have hs : a • c ∈ S := by
      dsimp only [S, a]
      rw [mem_sphere_zero_iff_norm, norm_smul,
        norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

    have hq : 0 < A (F (y, a • c)) (F (y, a • c)) :=
      hUR (show (y, a • c) ∈ U ×ˢ R from ⟨hy, hSR hs⟩)

    have hscale :
        F (y, a • c) = a • D (∑ i, c i • v i) := by
      simp only [F, y, Pi.smul_apply, smul_eq_mul,
        map_sum, map_smul, Finset.smul_sum, smul_smul]

    rw [hscale] at hq
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hq
    exact (mul_pos_iff_of_pos_left ha).mp
      ((mul_pos_iff_of_pos_left ha).mp hq)

  -- Any dependence among the lifts contradicts strict positivity.
  have hli : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    by_contra hi
    have h := hpos c (fun he ↦ hi (congrFun he i))
    simp [hc] at h

  refine ⟨Submodule.span ℝ (Set.range v),
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v),
    ?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro w hw
    obtain ⟨c, rfl⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    by_cases hc : c = 0
    · simp [hc]
    exact (hpos c hc).le


/-- Upper min-max bound obtained by approximating the first
`k + 1` eigenvectors through an arbitrary dense-range linear map. -/
theorem exists_upper_subspace_of_denseRange
    {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : X →L[ℝ] H)
    (B : X →L[ℝ] X →L[ℝ] ℝ)
    (b : HilbertBasis ℕ ℝ H)
    (eig : ℕ → ℝ) (u : ℕ → X)
    (hmono : Monotone eig)
    (hJu : ∀ i, J (u i) = b i)
    (heig : ∀ i (x : X),
      B (u i) x = eig i * ⟪b i, J x⟫_ℝ)
    (D : T →ₗ[ℝ] X) (hD : DenseRange D)
    (k : ℕ) {m : ℝ} (hm : eig k < m) :
    ∃ V : Submodule ℝ T,
      FiniteDimensional ℝ V ∧
      Module.finrank ℝ V = k + 1 ∧
      ∀ v ∈ V, B (D v) (D v) ≤ m * ‖J (D v)‖ ^ 2 := by
  classical
  let p : Fin (k + 1) → X := fun i ↦ u i.val
  let G : X →L[ℝ] X →L[ℝ] ℝ := (innerSL ℝ).bilinearComp J J
  let A : X →L[ℝ] X →L[ℝ] ℝ := m • G - B

  have hA (x y : X) :
      A x y = m * ⟪J x, J y⟫_ℝ - B x y := rfl

  have hgap (i : Fin (k + 1)) : 0 < m - eig i.val :=
    sub_pos.mpr
      ((hmono (Nat.lt_succ_iff.mp i.isLt)).trans_lt hm)

  have hp (c : Fin (k + 1) → ℝ) (hc : c ≠ 0) :
      0 < A (∑ i, c i • p i) (∑ i, c i • p i) := by
    let x : X := ∑ i, c i • p i

    -- Recover each coefficient using orthonormality.
    have hcoord (i : Fin (k + 1)) :
        ⟪b i.val, J x⟫_ℝ = c i := by
      dsimp only [x, p]
      rw [map_sum, inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, hJu, real_inner_smul_right,
          real_inner_self_eq_norm_sq, b.orthonormal.1 i.val,
          one_pow, mul_one]
      · intro j _ hji
        rw [map_smul, hJu, real_inner_smul_right,
          b.orthonormal.2 (Fin.val_ne_of_ne hji.symm),
          mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim

    -- Expand only the first argument of the shifted form.
    have hdiag :
        A x x = ∑ i : Fin (k + 1),
          (m - eig i.val) * c i ^ 2 := by
      change A (∑ i, c i • p i) x = _
      rw [map_sum A, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [p]
      rw [map_smul A, _root_.smul_apply, smul_eq_mul,
        hA, hJu, heig, hcoord i]
      ring

    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! hz
      exact hc (funext hz)

    change 0 < A x x
    rw [hdiag]
    refine Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hgap j).le (sq_nonneg _)) ?_
    exact ⟨i, Finset.mem_univ i,
      mul_pos (hgap i) (sq_pos_of_ne_zero hi)⟩

  obtain ⟨V, hfin, hdim, hV⟩ :=
    exists_pos_subspace_of_denseRange D hD A p hp

  refine ⟨V, hfin, hdim, fun v hv ↦ ?_⟩
  have h := hV v hv
  rw [hA, real_inner_self_eq_norm_sq] at h
  exact sub_nonneg.mp h


end UpperMinMax
end HeatDomain
