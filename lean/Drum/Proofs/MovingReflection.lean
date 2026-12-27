-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingMoment
public import Drum.Proofs.MovingPaths

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Scalar reflection distributions. With generator Δ the maximum of
a projected motion has law 2√(t V) for a gamma variable V of shape 1/2.
The bridge maximum has law √(t V) with V exponential of mean one. -/

theorem maxLaw_mean {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ y, y ∂maxLaw a c) = c / Real.Gamma a * Real.Gamma (a + 1/2) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let f (u : ℝ) := Real.exp (-u) * u^(a-1) / Real.Gamma a
  have hf : AEMeasurable (fun u => ENNReal.ofReal (f u)) μ := by
    apply Measurable.aemeasurable
    unfold f; fun_prop
  unfold maxLaw
  rw [integral_map_of_stronglyMeasurable (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have H := (kernel_moment (show -1 < a - 1/2 by linarith) zero_lt_one).2
  rw [Real.one_rpow,div_one,show 1 + (a - 1/2) = a + 1/2 by ring] at H
  rw [← H, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h : 0 < u := hu
  have h0 : 0 ≤ f u := by unfold f; positivity
  rw [ENNReal.toReal_ofReal h0, smul_eq_mul, Real.sqrt_eq_rpow, kernel,neg_one_mul,
    show a - 1/2 = (a-1) + 1/2 by ring, Real.rpow_add h]
  unfold f
  ring

theorem projection_mean {q : Heat} (hq : q ≠ .resolvent) (t : ℝ) :
    (∫ y, y ∂projectionMeasure q t) = q.coeff t := by
  cases q with
  | resolvent => exact (hq rfl).elim
  | content =>
    rw [projectionMeasure, maxLaw_mean (by norm_num), show (1:ℝ)/2+1/2 = 1 by norm_num,
      Real.Gamma_one, mul_one, Real.Gamma_one_half_eq, Heat.coeff]
  | trace =>
    rw [projectionMeasure, maxLaw_mean zero_lt_one, Real.Gamma_one, div_one,
      add_comm (1:ℝ) (1/2), Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
      Real.Gamma_one_half_eq, Heat.coeff, Real.sqrt_mul Real.pi_pos.le]
    ring

/-- External Brownian input with the reflection principle given in
distribution form. No heat or surface asymptotics are hypotheses. -/
structure ReflectedData (d : ℕ) (q : Heat) (t : ℝ) where
  μ : Measure (Path d)
  prob : IsProbabilityMeasure μ
  paths : ∀ᵐ p ∂μ, FullRange (points p none) ∧ p 0 = 0
  moments : Integrable (fun p => (1 + radius (points p none))^d + radius (points p none)) μ
  isotropic : ∀ i : ℕ, ∀ n m : Euc d, ‖n‖ = 1 → ‖m‖ = 1 →
    (∫ p, width (points p (some i)) n ∂μ) = ∫ p, width (points p (some i)) m ∂μ
  reflection : ∀ n : Euc d, ‖n‖ = 1 →
    Measure.map (fun p => width (points p none) n) μ = projectionMeasure q t
  killing : ∀ A : Set (Euc d), IsFiniteVolOpen A →
    (∫ p, swept A (points p none) ∂μ) = q.value A t

def ReflectionLaws (d : ℕ) : Prop :=
  ∀ q : Heat, q ≠ .resolvent → ∀ t : ℝ, 0 < t → Nonempty (ReflectedData d q t)

theorem brownian_of_reflection (h : ReflectionLaws d) : Brownian d := by
  intro q hq t ht
  obtain ⟨P⟩ := h q hq t ht
  refine ⟨⟨P.μ,P.prob,P.paths,P.moments,P.isotropic,?_,P.killing⟩⟩
  intro n hn
  have hm : AEMeasurable (fun p => width (points p none) n) P.μ := by
    have h0 : Measurable (fun p => sampleWidth none p n) := by
      apply Measurable.iSup
      intro j
      exact (show Continuous (fun p : Path d => -⟪p (sampleIndex none j),n⟫)
        by fun_prop).measurable
    refine h0.aemeasurable.congr ?_
    filter_upwards [P.paths] with p hp using width_as_sup hp.1 hp.2 _ _
  have H := projection_mean hq t
  rwa [← P.reflection n hn, integral_map hm (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable] at H

end Moving
end Drum
end
