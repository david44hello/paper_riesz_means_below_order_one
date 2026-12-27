-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionProfile
public import Drum.Proofs.ProjectionCylinder

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Compactness in finite volume

For a weakly converging form sequence, the shifted plane-wave pairings
converge pointwise. The momentum cutoff (E - kinetic)₊ is integrable.
Removing this cutoff costs at most the uniform bound on form energy.
The proof works on unbounded open sets as well. -/

theorem profileMassInt (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U) :
    Integrable (fun ξ => ‖profile hU m ξ‖ ^ 2) := by
  apply (squareInt (low m)).congr
  filter_upwards [profileAE hU hm] with ξ he
  rw [he]

theorem cutMassInt (hU : IsFiniteVolOpen U) {m : H d} (hm : m ∈ form U)
    {E : ℝ} (hE : 0 < E) :
    Integrable (fun ξ => inside E ξ * ‖profile hU m ξ‖ ^ 2) ∧
    (∫ ξ, inside E ξ * ‖profile hU m ξ‖ ^ 2) ≤ E * ‖low m‖ ^ 2 := by
  have hi := (profileMassInt hU hm).const_mul E
  have hm' := profileMeas hU hm
  have hn (p : Euc d) : 0 ≤ inside E p * ‖profile hU m p‖ ^ 2 :=
    mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hl (p : Euc d) : inside E p * ‖profile hU m p‖ ^ 2 ≤ E * ‖profile hU m p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (sq_nonneg _)) hE.le) (sq_nonneg _)
  refine ⟨hi.mono' (Measurable.aestronglyMeasurable (by unfold inside kinetic; fun_prop)) ?_, ?_⟩
  · exact Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (hn p)]; exact hl p
  · rw [← profileMass hU hm, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall hn) hi (Eventually.of_forall hl)

theorem weakMass (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) {f : ℕ → H d} {m : H d}
    (hf : ∀ n, f n ∈ form U) (hl : WeakLimit f m)
    (h1 : ∀ n, ‖low (f n)‖ ^ 2 = 1)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ n, ‖f n‖ ^ 2 ≤ C) :
    ‖low m‖ ^ 2 = 1 := by
  have hm := form_weak hf hl
  have hwl : WeakLimit (fun n => low (f n)) (low m) := fun L => hl (L.comp (lowL d))
  refine le_antisymm (hwl.lower (b := fun _ => 1) (fun n => (h1 n).le) tendsto_const_nhds) ?_
  by_contra! hlt
  let E := (C + 1)/(1 - ‖low m‖ ^ 2)
  have hE : 0 < E := div_pos (by positivity) (sub_pos.mpr hlt)
  have he : E * (1 - ‖low m‖ ^ 2) = C + 1 := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  let G := fun v : H d => fun ξ => inside E ξ * ‖profile hU v ξ‖ ^ 2
  have ht : Tendsto (fun n => ∫ ξ, G (f n) ξ) atTop (𝓝 (∫ ξ, G m ξ)) := by
    have hi := Integrable.of_integral_ne_zero ((ballMass hd hE).trans_ne (Lpos d hE).ne')
    apply tendsto_integral_of_dominated_convergence (fun p : Euc d => inside E p * vol U)
      (fun n => (cutMassInt hU (hf n) hE).1.aestronglyMeasurable) (hi.mul_const _)
    · intro n
      refine Eventually.of_forall fun p => ?_
      have hp : 0 ≤ inside E p := le_max_right _ _
      change ‖inside E p * ‖profile hU (f n) p‖ ^ 2‖ ≤ inside E p * vol U
      rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hp
      simpa only [h1, mul_one] using profileBound hU (f n) p
    · refine Eventually.of_forall fun p => ?_
      exact ((hl.complex (point hU p)).norm.pow 2).const_mul _
  have hlower (n : ℕ) : E - C ≤ ∫ p, G (f n) p := by
    have hmass := profileMassInt hU (hf n)
    obtain ⟨hen, hene⟩ := profileEnergy hU (hf n)
    have hi := (cutMassInt hU (hf n) hE).1
    have hi' : Integrable (fun ξ => E * ‖profile hU (f n) ξ‖ ^ 2 -
        kinetic ξ * ‖profile hU (f n) ξ‖ ^ 2) := (hmass.const_mul E).sub hen
    have hx := integral_mono hi' hi (by
      intro ξ
      dsimp only
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [integral_sub (hmass.const_mul _) hen, integral_const_mul,
      profileMass hU (hf n), hene, h1] at hx
    exact le_trans (by linarith [hb n]) hx
  have h := (le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hlower)).trans
    (cutMassInt hU hm hE).2
  linarith

end Projection

end Drum
end
