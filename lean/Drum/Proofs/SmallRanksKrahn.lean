-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksSplit
public import Drum.Proofs.SmallRanksGeometric

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-! ## Krahn–Szegő from the bounded Faber–Krahn inequality

The two-dimensional min–max space gives a trial with balanced signs.
Approximation away from its zero level allows the first-rank estimate
on each sign set separately, including the case of an empty sign set. -/

namespace SignBalance

variable {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem first_rayleigh (hv : v ∈ testFunctions U) :
    dirichletEig U 1 * mass v ≤ energy v := by
  by_cases hz : v = 0
  · rw [hz, show mass (0 : Euc d → ℝ) = 0 by simp [mass], mul_zero]
    exact energy_nonneg _
  have hm := Projection.coreMassPos hv hz
  rw [← le_div_iff₀ hm]
  refine UpperTrial.coreBound (Submodule.span ℝ {v}) (Submodule.span_le.mpr ?_)
    (finrank_span_singleton hz) ?_
  · simpa using hv
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have he : mass (c • v) = c ^ 2 * mass v := by
      simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
    rw [energy_mul hv, he, mul_left_comm, div_mul_cancel₀ _ hm.ne']

theorem on_small_set {j : ℕ → ℝ} (hf : FaberKrahnBounded j)
    (hd : 2 ≤ d) (hU : IsBoundedPosOpen U)
    {W : Set (Euc d)} (ho : IsOpen W) (hs : W ⊆ U) (hw : vol W ≤ vol U / 2) :
    ∀ v ∈ testFunctions W,
      (2 : ℝ) ^ (2 / (d : ℝ)) * j d ^ 2 / volRadius U ^ 2 * mass v ≤ energy v := by
  intro v hv
  by_cases hz : v = 0
  · rw [hz, show mass (0 : Euc d → ℝ) = 0 by simp [mass], mul_zero]
    exact energy_nonneg _
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  have hW : IsBoundedPosOpen W := ⟨ho, hU.2.1.subset hs,
    ho.measure_pos volume ⟨x, hv.2.2 (subset_tsupport v hx)⟩⟩
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hu := hU.isFiniteVolOpen.vol_pos
  have hr : volRadius W ≤ volRadius U / (2 : ℝ) ^ (1 / (d : ℝ)) := by
    rw [volRadius, volRadius, ← Real.div_rpow (by positivity) (by positivity),
      show vol U / unitBallVol d / 2 = vol U / 2 / unitBallVol d by ring]
    exact Real.rpow_le_rpow (div_nonneg hW.isFiniteVolOpen.vol_pos.le hω.le)
      (div_le_div_of_nonneg_right hw hω.le) (by positivity)
  have hr' := radius_pos hW.isFiniteVolOpen
  have he := div_le_div_of_nonneg_left (sq_nonneg (j d)) (sq_pos_of_pos hr')
    (pow_le_pow_left₀ hr'.le hr 2)
  rw [div_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
    show 1 / (d : ℝ) * 2 = 2 / (d : ℝ) by ring, div_div_eq_mul_div, mul_comm] at he
  exact (mul_le_mul_of_nonneg_right (he.trans (hf hd hW))
    (Projection.coreMassPos hv hz).le).trans (first_rayleigh hv)

end SignBalance

open SignBalance

theorem krahnSzego_of_faberKrahn {j : ℕ → ℝ} (hf : FaberKrahnBounded j) :
    KrahnSzegoBounded j := by
  intro d hd U hU
  have hfin := hU.isFiniteVolOpen
  apply le_csInf (eigSet_nonempty (by omega) hU.1 (nonempty hfin) 1)
  rintro m ⟨V, hV, hdV, hm⟩
  obtain ⟨v, hv, hz, hpos, hneg⟩ := exists_balanced hfin hV hdV
  have ht := hV hv
  have hn := (testFunctions U).neg_mem ht
  have hr := radius_pos hfin
  refine le_of_mul_le_mul_right (le_trans ?_ (hm v hv)) (Projection.coreMassPos ht hz)
  exact split_rayleigh ht (by positivity)
    (on_small_set hf hd hU (pos_open ht.1.continuous) (pos_sub ht) hpos)
    (on_small_set hf hd hU (pos_open hn.1.continuous) (pos_sub hn) hneg)

/-- The direct geometric version of the reduction. -/
theorem krahnSzegoBalls_of_faberKrahn (hf : FaberKrahnBalls) : KrahnSzegoBalls := by
  intro d hd U hU
  rw [eig_halfVolBall hU.isFiniteVolOpen]
  exact krahnSzego_of_faberKrahn (faberKrahn_of_balls hf) hd hU

end PowerRanks
end Drum
