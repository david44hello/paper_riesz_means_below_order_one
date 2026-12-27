-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Inverse-fourth-moment argument adapted from Dave Goel's PolyaSums,
-- Proofs/SmallNDirichlet.lean, lines 323–350. Apache License 2.0.
-- Uses integer powers and a separate hypothesis for the low dimensions.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksGamma

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-! ## Numerical part of [Sums], proof of Lemma 5.4 (p. 13)

As in PolyaSums, the first positive zero of J of order d/2 - 1 is an
argument j d shared with both geometric inequalities. The only properties
of the rest of the zeros needed here are positivity and the Rayleigh sum.
The indexing starts at zero. -/

/-- G. N. Watson (1944), §15.51, restricted to the dimensions where used. -/
def WatsonSum (j : ℕ → ℝ) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → d ≤ 23 → ∃ z : ℕ → ℝ,
    z 0 = j d ∧ (∀ i, 0 < z i) ∧
    HasSum (fun i => (z i ^ 4)⁻¹) (1 / (16 * ((d : ℝ) / 2) ^ 2 * ((d : ℝ) / 2 + 1)))

/-- G. N. Watson (1944), §15.3, restricted to the dimensions where used. -/
def WatsonLarge (j : ℕ → ℝ) : Prop :=
  ∀ {d : ℕ}, 24 ≤ d → ((d : ℝ) / 2 - 1) * ((d : ℝ) / 2 + 1) < j d ^ 2

/-- The planar improvement comes from the strict inverse fourth moment bound. -/
theorem watson_strict {j : ℕ → ℝ} (hw : WatsonSum j) {d : ℕ} (hd : 2 ≤ d)
    (hu : d ≤ 23) :
    4 * ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) / 2 + 1) < j d ^ 2 := by
  obtain ⟨z, hz, hp, hsum⟩ := hw hd hu
  have he := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ)
    (fun i _ => inv_nonneg.mpr (by positivity))
  rw [hsum.tsum_eq, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), one_div] at he
  have h0 := hp 0
  have h1 := hp 1
  have h4 := (inv_lt_inv₀ (pow_pos h0 4) (by positivity)).mp
    ((lt_add_of_pos_right _ (show 0 < (z 1 ^ 4)⁻¹ by positivity)).trans_le he)
  rw [hz] at h4
  refine lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  norm_num only [show (2 : ℕ) * 2 = 4 by decide, show (4 : ℝ) ^ 2 = 16 by norm_num]
  exact h4

/-- The factor on the prediction for each of the two low ranks. -/
def firstFactor (d : ℕ) : ℝ :=
  if d = 2 then Real.sqrt 2 else ((d : ℝ) / 2) ^ (2 / (d : ℝ))

/-- The quantity Gν of [Sums], strengthened to 4√2 in the plane. -/
def firstThreshold (d : ℕ) : ℝ :=
  4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * firstFactor d

theorem firstThreshold_plane : firstThreshold 2 = 4 * Real.sqrt 2 := by
  norm_num [firstThreshold, firstFactor, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]

theorem firstThreshold_higher {d : ℕ} (hd : 3 ≤ d) :
    let ν := (d : ℝ) / 2
    firstThreshold d = 4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) := by
  intro ν
  rw [firstThreshold, firstFactor, ite_eq_right (show d ≠ 2 by omega),
    show (4 : ℝ) / d = 2 / ν by unfold ν; ring,
    show (2 : ℝ) / d = 1 / ν by unfold ν; ring]

/-- Numerical citation boundary, if one takes the zero bound in the proof
of [Sums], Lemma 5.4 directly. The next theorem derives it from Watson. -/
def BesselLower (j : ℕ → ℝ) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → firstThreshold d ≤ j d ^ 2

theorem bessel_strict_of_watson {j : ℕ → ℝ} (hs : WatsonSum j) (hl : WatsonLarge j)
    {d : ℕ} (hd : 2 ≤ d) : firstThreshold d < j d ^ 2 := by
  rcases hd.eq_or_lt with rfl | hd'
  · rw [firstThreshold_plane]
    have h := watson_strict hs (d := 2) le_rfl (by decide)
    norm_num at h
    exact h
  rw [firstThreshold_higher hd']
  by_cases h : 24 ≤ d
  · exact (stirling_gamma_upper_d24 d h).trans_lt (hl h)
  · exact (G_nu_le_watson d hd (by omega)).trans_lt (watson_strict hs hd (by omega))

theorem besselLower_of_watson {j : ℕ → ℝ} (hs : WatsonSum j) (hl : WatsonLarge j) :
    BesselLower j :=
  fun hd => (bessel_strict_of_watson hs hl hd).le

end PowerRanks
end Drum
