-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RearrangeDefs
public import Drum.Proofs.PolarIntegral

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Rearrange
variable {d : ℕ}

namespace Polar

/-- Contribution of the four combinations of two reflected pairs.
The two equal-side interactions have coefficient s and the crossed ones t. -/
def four (a a' b b' s t : ℝ) : ℝ :=
  a * (b * s) + a' * (b * t) + (a * (b' * t) + a' * (b' * s))

/-- Sorting both pairs increases their combined contribution. Only the
difference of the two weights needs a sign. -/
theorem four_le (a a' b b' : ℝ) {s t : ℝ} (hst : t ≤ s) :
    four a a' b b' s t ≤ four (max a a') (min a a') (max b b') (min b b') s t := by
  unfold four
  rcases le_total a' a with ha | ha <;> rcases le_total b' b with hb | hb
  · rw [max_eq_left ha, min_eq_right ha, max_eq_left hb, min_eq_right hb]
  · rw [max_eq_left ha, min_eq_right ha, max_eq_right hb, min_eq_left hb]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (sub_nonneg.mpr hst)]
  · rw [max_eq_right ha, min_eq_left ha, max_eq_left hb, min_eq_right hb]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (sub_nonneg.mpr hst)]
  · rw [max_eq_right ha, min_eq_left ha, max_eq_right hb, min_eq_left hb]
    exact le_of_eq (by ring)

def interaction (g : Euc d → ℝ) (w : ℝ → ℝ) (x y : Euc d) :=
  g x * (g y * w (dist x y))

def row (g : Euc d → ℝ) (w : ℝ → ℝ) (x : Euc d) :=
  ∫ y, interaction g w x y

theorem integralPair_eq (g : Euc d → ℝ) (w : ℝ → ℝ) :
    integralPair g w = ∫ x, row g w x := by
  simp only [integralPair, row, interaction, integral_const_mul]

variable {R : ℝ} {g : Euc d → ℝ} {w : ℝ → ℝ}

theorem OnBall.interaction_integrable (hg : OnBall R g) (hw : Continuous w) (x : Euc d) :
    Integrable (interaction g w x) := by
  apply OnBall.integrable (R := R)
  constructor
  · exact continuous_const.mul (hg.cont.mul (hw.comp (continuous_const.dist continuous_id)))
  · intro y hy
    simp [interaction, hg.off y hy]

theorem OnBall.row_integrable (hg : OnBall R g) (hw : Continuous w) :
    Integrable (row g w) := by
  have hi : Integrable (fun z : Euc d × Euc d => interaction g w z.1 z.2)
      (volume.prod volume) := by
    have hc : Continuous (fun z : Euc d × Euc d => interaction g w z.1 z.2) :=
      (hg.cont.comp continuous_fst).mul ((hg.cont.comp continuous_snd).mul
        (hw.comp (continuous_fst.dist continuous_snd)))
    apply hc.integrable_of_hasCompactSupport
    have hK := isCompact_closedBall (0 : Euc d) R
    refine HasCompactSupport.intro (hK.prod hK) ?_
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right] at hxy
    rcases not_and_or.mp hxy with hx | hy
    · simp [interaction, hg.off x (le_of_not_ge hx)]
    · simp [interaction, hg.off y (le_of_not_ge hy)]
  exact hi.integral_prod_left

namespace Mirror

variable (S : Mirror d)

/-- Pair the outer variable, then the inner one. The comparison is now
between four interactions on each side, including at fixed points of σ. -/
theorem sort_integralPair (hg : OnBall R g) (hs : OnBall R (S.sort g))
    (hw : Continuous w) (ha : AntitoneOn w (Ici 0)) :
    integralPair g w ≤ integralPair (S.sort g) w := by
  rw [integralPair_eq, integralPair_eq]
  apply S.integral_le_of_pair (hg.row_integrable hw) (hs.row_integrable hw)
  intro x hx
  have ig := hg.interaction_integrable hw
  have isort := hs.interaction_integrable hw
  dsimp only [pairSum, row]
  rw [← integral_add (ig x) (ig (S.σ x)), ← integral_add (isort x) (isort (S.σ x))]
  apply S.integral_le_of_pair ((ig x).add (ig (S.σ x))) ((isort x).add (isort (S.σ x)))
  intro y hy
  have hdist : dist (S.σ x) y = dist x (S.σ y) := by
    rw [← S.iso.dist_eq x (S.σ y), S.inv y]
  have ht : w (dist x (S.σ y)) ≤ w (dist x y) :=
    ha (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr dist_nonneg) (S.closer x y hx hy)
  dsimp only [pairSum, Pi.add_apply, interaction]
  rw [S.iso.dist_eq x y, hdist, (S.sort_near g hx).1, (S.sort_near g hx).2,
    (S.sort_near g hy).1, (S.sort_near g hy).2]
  exact four_le (g x) (g (S.σ x)) (g y) (g (S.σ y)) ht

end Mirror

end Polar

end Rearrange
end Drum
end
