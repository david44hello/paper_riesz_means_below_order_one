-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionShift

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

/-! ## Lower projection estimate

The cutoff and momentum variables are integrated together. The two
nonnegative errors are bounded by the Weyl deficit via a finite real
orthonormal family whose energies are bounded above by the min–max values.
The joint square completion therefore retains a single Dirichlet test.
The chord and beta product formulas identify its transfer coefficient.
-/

/-- Finite spectral data in Fourier coordinates. The energy inequalities
    suffice since each active mode enters the deficit with negative sign
    for its mass and positive sign for its kinetic energy. -/
def SpectralInput : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∀ S : Finset ℕ,
    ∃ (φ : ℕ → Euc d → ℂ) (M : Submodule ℝ (H d)),
      Parseval U S φ ∧ Modulations S φ M ∧ (M : Set (H d)) ⊆ closure (coreSet U)

theorem spectralInput_proof : SpectralInput := by
  intro d hd U hU S
  let N := S.sup id + 1
  have hN {j : ℕ} (hj : j ∈ S) : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  obtain ⟨b₀,hb₀⟩ := makeFamily hd hU N
  let b := fun j => if j < N then b₀ j else 0
  have hb (j : ℕ) (hj : j < N) : b j ∈ form U ∧ ‖low (b j)‖ ^ 2 = 1 ∧
      ‖b j‖ ^ 2 ≤ 1 + dirichletEig0 U j ∧ ∀ i < j, ⟪low (b i), low (b j)⟫ = 0 := by
    simp only [b, ite_eq_left hj]
    obtain ⟨h,h1,h2,h3⟩ := hb₀ j hj
    exact ⟨h,h1,h2,fun i hi => by rw [ite_eq_left (hi.trans hj)]; exact h3 i hi⟩
  let φ := fun j => profile hU (b j)
  have hm (j : ℕ) (hj : j ∈ S) := (hb j (hN hj)).1
  have horth (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      ⟪low (b i), low (b j)⟫ = if i = j then 1 else 0 := by
    split_ifs with h
    · subst j
      rw [real_inner_self_eq_norm_sq, (hb i (hN hi)).2.1]
    · rcases lt_or_gt_of_ne h with h | h
      · exact (hb j (hN hj)).2.2.2 i h
      · rw [real_inner_comm]
        exact (hb i (hN hi)).2.2.2 j h
  have hmeas (j : ℕ) : Measurable (φ j) := by
    by_cases hj : j < N
    · exact profileMeas hU (hb j hj).1
    · apply profileMeas hU
      simp [b, hj]
  refine ⟨φ, form U, ?_, ?_, formDense U⟩
  · refine ⟨hmeas, ?_, massP hU, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hatP hU]
      exact (hatCont (indicatorInt hU)).measurable
    · intro j hj
      exact (profileMass hU (hm j hj)).trans (hb j (hN hj)).2.1
    · intro j hj
      exact (profileEnergy hU (hm j hj)).1
    · intro j hj
      refine (profileEnergy hU (hm j hj)).2.trans_le ?_
      rw [(hb j (hN hj)).2.1]
      linarith only [(hb j (hN hj)).2.2.1]
    · intro T hT c
      exact orthIntegral hU (fun j hj => hm j (hT hj))
        (fun i hi j hj => horth i (hT hi) j (hT hj)) c
    · intro j hj p
      exact profilePair hU (hm j hj) p
  · exact ⟨fun j hj => profileReal hU (hm j hj),
      fun j hj c p => modStable hU (hm j hj) c p⟩

theorem fromInputs (hspec : SpectralInput)
    (hpl : ∀ {d : ℕ} {U : Set (Euc d)}, IsFiniteVolOpen U → CorePlancherel U)
    (hball : ∀ d : ℕ, 1 ≤ d → BallLaw d) : ProjectionEstimate := by
  intro d hd U hU k σ hk hs
  obtain ⟨φ, M, hp, hm, hdense⟩ := hspec hd hU (index hd hU k)
  have hb := hball d hd
  have hu := meanBelongs hd hU hk hs hb hp hm
  have hpi := Integrable.of_integral_ne_zero (hp.massP.trans_ne hU.vol_pos.ne')
  obtain ⟨v, hv, hlim⟩ := approximation (hpl hU) hdense hu hp.measP hpi
  obtain ⟨hi, he⟩ := averagedEstimate hd hU hk hs hb hp
  exact ⟨mean U (index hd hU k) φ k σ, v, hv, hi, he, hlim⟩

end Projection

open Projection in
/-- The lower projection estimate of §§2–3, with a common sequence in the
    real Dirichlet core for every positive cost parameter. -/
theorem projectionEstimate_proof : ProjectionEstimate :=
  fromInputs spectralInput_proof corePlancherel ballLaw

end Drum
end
