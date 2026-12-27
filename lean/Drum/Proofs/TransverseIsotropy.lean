-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseLimits
public import Drum.Proofs.TransverseRadial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {B : Set (Euc n)} {A : Euc n → ℝ} {b : ℝ}

/-- Orthogonal invariance via a single reflection swapping two equal-length
vectors. The argument works with any invariant measurable truncation. -/
theorem rotate_integral (hm : MeasurableSet B)
    (hb : ∀ x y, ‖x‖ = ‖y‖ → (x ∈ B ↔ y ∈ B))
    (ha : ∀ x y, ‖x‖ = ‖y‖ → A x = A y)
    {u v : Euc n} (he : ‖u‖ = ‖v‖) :
    (∫ p in B, directional A u p ∂angular n) =
      ∫ p in B, directional A v p ∂angular n := by
  let R : Euc n ≃ₗᵢ[ℝ] Euc n := (ℝ ∙ (u - v))ᗮ.reflection
  have hr : R u = v := Submodule.reflection_sub he
  rw [angular, Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    ← integral_indicator hm, ← integral_indicator hm,
    ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (B.indicator (directional A v))]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have hB := hb (R p) p (R.norm_map p)
  have hA := ha (R p) p (R.norm_map p)
  simp only [Set.indicator, hB, directional, coordPhase, hA, ← hr, R.inner_map_map]

theorem angular_upper (hn : 1 ≤ n) (hc : IsCompact B) (hin : B ⊆ ball n)
    (hb : ∀ x y, ‖x‖ = ‖y‖ → (x ∈ B ↔ y ∈ B))
    (ha : ∀ x y, ‖x‖ = ‖y‖ → A x = A y)
    (h0 : ∀ p, 0 ≤ A p) (hA : ContinuousOn A B)
    (hint : IntegrableOn A (ball n) (angular n))
    (he : (∫ p in ball n, A p ∂angular n) = b) :
    UpperMoment B A b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hbase : (∫ p in B, A p ∂angular n) ≤ b := by
    rw [← he]
    exact setIntegral_mono_set hint (Eventually.of_forall h0) (Eventually.of_forall hin)
  refine ⟨hbase, ?_⟩
  intro g
  let z := fun i : Fin n => ‖g‖ • (EuclideanSpace.single i (1 : ℝ) : Euc n)
  have heq (i : Fin n) :
      (∫ p in B, directional A g p ∂angular n) =
      ∫ p in B, directional A (z i) p ∂angular n :=
    rotate_integral hc.measurableSet hb ha (by simp [z, norm_smul])
  have hi (i : Fin n) : IntegrableOn (directional A (z i)) B (angular n) :=
    (directional_cont hA _).integrableOn_compact hc
  have hp (x : Euc n) :
      ∑ i, directional A (z i) x = ‖g‖ ^ 2 * (A x * ‖x‖ ^ 2) := by
    simp only [directional, z, coordPhase, real_inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, mul_pow, EuclideanSpace.norm_sq_eq x, Real.norm_eq_abs, sq_abs,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : (n : ℝ) * (∫ p in B, directional A g p ∂angular n) ≤
      ‖g‖ ^ 2 * (∫ p in B, A p ∂angular n) := by
    rw [show (n : ℝ) * (∫ p in B, directional A g p ∂angular n) =
        ∑ i, ∫ p in B, directional A (z i) p ∂angular n by simp_rw [← heq]; simp,
      ← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
      ((hint.mono_set hin).const_mul _) ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    rw [hp x]
    have hlt : ‖x‖ < 1 := by simpa [ball] using hin hx
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h0 _)
      (by nlinarith [norm_nonneg x])) (sq_nonneg _)
  rw [div_pow, Real.sq_sqrt hn'.le, div_mul_eq_mul_div, le_div_iff₀ hn', mul_comm _ (n : ℝ)]
  exact hsum.trans (mul_le_mul_of_nonneg_left hbase (sq_nonneg _))

end Transverse
end Drum
end
