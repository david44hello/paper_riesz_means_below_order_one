-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedDual
public import Drum.Proofs.FixedGalerkin

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Applying the finite-dimensional computation to test functions -/

private def Nice (v : Euc d → ℝ) : Prop := Continuous v ∧ HasCompactSupport v

private lemma Nice.int {f g : Euc d → ℝ} (hf : Nice f) (hg : Nice g) :
    Integrable (fun x => f x * g x) :=
  (hf.1.mul hg.1).integrable_of_hasCompactSupport (hf.2.mul_right (f' := g))

private def pairing {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E →ₗ[ℝ] (Euc d → ℝ))
    (hf : ∀ x, Nice (F x)) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun x y => ∫ z, F x z * F y z) ?_ ?_ ?_ ?_
  · intro x y z
    simp only [map_add, Pi.add_apply, add_mul, integral_add ((hf x).int (hf z)) ((hf y).int (hf z))]
  · intro c x y
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  · intro x y z
    simp only [map_add, Pi.add_apply, mul_add, integral_add ((hf x).int (hf y)) ((hf x).int (hf z))]
  · intro c x y
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

private theorem pairing_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E →ₗ[ℝ] (Euc d → ℝ)) (hf : ∀ x, Nice (F x)) (x y) :
    pairing F hf x y = pairing F hf y x :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private theorem pairing_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E →ₗ[ℝ] (Euc d → ℝ)) (hf : ∀ x, Nice (F x)) (x) :
    pairing F hf x x = mass (F x) := by
  unfold mass
  simp only [sq]
  rfl

variable {V : Submodule ℝ (Euc d → ℝ)}

private theorem core_test (hV : V ≤ testFunctions U) (v : V) : Test v.val :=
  ⟨(hV v.property).1.of_le (by simp), (hV v.property).2.1⟩

private def partialMap (hV : V ≤ testFunctions U) (i : Fin d) :
    V →ₗ[ℝ] (Euc d → ℝ) where
  toFun := fun v => pd i v.val
  map_add' := by
    intro v w
    funext x
    change pd i (v.val + w.val) x = _
    unfold pd
    rw [fderiv_add ((core_test hV v).diff x) ((core_test hV w).diff x)]
    rfl
  map_smul' := by
    intro c v
    funext x
    change pd i (fun y => c * v.val y) x = _
    unfold pd
    rw [fderiv_const_mul ((core_test hV v).diff x)]
    rfl

private theorem nice_pd (hV : V ≤ testFunctions U) (i : Fin d) (v : V) :
    Nice (partialMap hV i v) := by
  have hv := core_test hV v
  exact ⟨(hv.1.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := EuclideanSpace.single i 1)), (hv.2.fderiv ℝ).comp_left
      (g := fun L : Euc d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl⟩

private theorem mass_definite (hV : V ≤ testFunctions U) (v : V) (hm : mass v.val = 0) :
    v = 0 := by
  have hv := core_test hV v
  apply Subtype.ext
  funext x
  change v.val x = 0
  by_contra h
  have hpos : 0 < mass v.val :=
    (show Continuous (fun x => v.val x ^ 2) from hv.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hv.2.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
      (fun _ => sq_nonneg _) (pow_ne_zero 2 h)
  exact hpos.ne' hm

private def meanForm (hV : V ≤ testFunctions U) : V →ₗ[ℝ] ℝ where
  toFun := fun v => ∫ x in U, v.val x
  map_add' := fun v w => integral_add (core_test hV v).int.integrableOn
    (core_test hV w).int.integrableOn
  map_smul' := fun c v => integral_const_mul c v.val

theorem gain_eq (hU : IsFiniteVolOpen U) {v : Euc d → ℝ} (hv : v ∈ testFunctions U)
    (s : ℝ) : vol U - cost U s v = 2 * (∫ x in U, v x) - mass v - s * energy v := by
  have hi : IntegrableOn v U :=
    (hv.1.continuous.integrable_of_hasCompactSupport hv.2.1).integrableOn
  have hj : IntegrableOn (fun x => v x ^ 2) U :=
    ((show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))).integrableOn
  have he : (∫ x in U, v x ^ 2) = mass v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hz : v x = 0 := by
      by_contra hn
      exact hx (hv.2.2 (subset_tsupport _ (Function.mem_support.mpr hn)))
    simp [hz]
  have hc : IntegrableOn (fun _ => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  have h1 : (∫ _ in U, (1 : ℝ)) = vol U := by simp [vol, Measure.real]
  unfold cost
  simp_rw [sub_sq, one_pow, mul_one]
  have hs : IntegrableOn (fun x => 1 - 2 * v x) U := hc.sub (hi.const_mul 2)
  rw [integral_add hs hj, integral_sub hc (hi.const_mul 2),
    integral_const_mul, he, h1]
  ring

theorem finite_core_gain [FiniteDimensional ℝ V] (hU : IsFiniteVolOpen U)
    (hV : V ≤ testFunctions U) :
    ∃ n : ℕ, ∃ w e : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ e i) ∧
      ∀ s : ℝ, 0 ≤ s →
        IsGreatest (Set.range fun x : V => vol U - cost U s x.val)
          (∑ i, w i / (1 + s * e i)) := by
  have hn (v : V) : Nice (V.subtype v) :=
    ⟨(core_test hV v).1.continuous, (core_test hV v).2⟩
  let M := pairing V.subtype hn
  let B := ∑ i : Fin d, pairing (partialMap hV i) (nice_pd hV i)
  have hm (v : V) : M v v = mass v.val := pairing_self V.subtype hn v
  have hb (v : V) : B v v = energy v.val := by
    have hi (i : Fin d) : Integrable (fun x => pd i v.val x ^ 2) := by
      simp only [sq]
      exact (nice_pd hV i v).int (nice_pd hV i v)
    unfold energy gradSq B
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [LinearMap.sum_apply, pairing_self]
    rfl
  have hbs (v w : V) : B v w = B w v := by
    simp only [B, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => pairing_symm _ _ v w
  obtain ⟨n, w, e, hw, he, h⟩ := finite_gain M B (meanForm hV) (pairing_symm _ _)
    (fun x => (hm x).symm ▸ (show 0 ≤ mass x.val from integral_nonneg fun _ => sq_nonneg _))
    (fun x hx => mass_definite hV x ((hm x).symm.trans hx))
    hbs (fun x => (hb x).symm ▸ energy_nonneg x.val)
  refine ⟨n, w, e, hw, he, fun s hs => ?_⟩
  have hg (x : V) : vol U - cost U s x.val = 2 * meanForm hV x - M x x - s * B x x := by
    rw [hm, hb, gain_eq hU (hV x.property)]
    rfl
  simp_rw [hg]
  exact h s hs

end Fixed
end Drum
end
