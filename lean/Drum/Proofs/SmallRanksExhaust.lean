-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Radius monotonicity and the classical bounds follow Dave Goel's
-- PolyaSums, Proofs/Exhaustion.lean and Defs/Basic.lean (Apache 2.0).
-- The exhaustion here uses the variational core of Drum.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksTwo
public import Drum.Proofs.AxialTransfer
public import Drum.Proofs.UpperTrialMinmax

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

variable {d : ℕ} {U W : Set (Euc d)}

/-! ## Inner exhaustion on the compactly supported min–max core -/

theorem eventually_bounded_cut (hU : IsFiniteVolOpen U) :
    ∀ᶠ n in atTop, IsBoundedPosOpen (Axial.cut U n) := by
  obtain ⟨x, hx⟩ := nonempty hU
  obtain ⟨m, hm⟩ := mem_iUnion.mp (show x ∈ ⋃ m, Axial.cut U m by
    rw [Axial.cut_union]; exact hx)
  filter_upwards [eventually_ge_atTop m] with n hn
  have ho := Axial.cut_open hU.1 n
  exact ⟨ho, Axial.cut_bd U n, ho.measure_pos volume ⟨x, Axial.cut_mono U hn hm⟩⟩

/-- Eigenvalue convergence for the intersections with balls, at every fixed
rank. Each near-minimizing space has a common compact support, so eventually
it is an admissible space in the very same Rayleigh quotient problem. -/
theorem tendsto_eig_cut (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (k : ℕ) :
    Tendsto (fun n => dirichletEig0 (Axial.cut U n) k) atTop (𝓝 (dirichletEig0 U k)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_bounded_cut hU] with n hn
    exact ha.trans_le (dirichletEig0_anti_domain hd hn.1 (nonempty hn.isFiniteVolOpen)
      inter_subset_left k)
  · intro a ha
    obtain ⟨r, ⟨V, hv, hdim, hr⟩, hra⟩ :=
      exists_lt_of_csInf_lt (eigSet_nonempty hd hU.1 (nonempty hU) k) ha
    obtain ⟨K, hK, hKU, hVK⟩ := Axial.compact_trials hv (by omega)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Euc d)
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with n hn
    have hs : K ⊆ Axial.cut U n := subset_inter hKU
      (hR.trans (Metric.ball_subset_ball ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))))
    refine lt_of_le_of_lt (UpperTrial.coreBound V ?_ hdim hr) hra
    exact hVK.trans fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.trans hs⟩

/-- It suffices to prove an antitone lower bound on bounded subdomains. -/
theorem eig_of_bounded (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (k : ℕ) {a : ℝ}
    (h : ∀ W ⊆ U, IsBoundedPosOpen W → a ≤ dirichletEig W k) :
    a ≤ dirichletEig U k := by
  apply ge_of_tendsto (tendsto_eig_cut hd hU (k-1))
  filter_upwards [eventually_bounded_cut hU] with n hn
  exact h (Axial.cut U n) inter_subset_left hn

theorem radius_pos (hU : IsFiniteVolOpen U) : 0 < volRadius U :=
  Real.rpow_pos_of_pos (div_pos hU.vol_pos (unitBall_example d).vol_pos) _

theorem radius_mono (hU : IsFiniteVolOpen U) (hs : W ⊆ U) :
    volRadius W ≤ volRadius U := by
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hv : vol W ≤ vol U := ENNReal.toReal_mono hU.2.2.ne (measure_mono hs)
  exact Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hω.le)
    (div_le_div_of_nonneg_right hv hω.le) (by positivity)

theorem radius_bound_of_bounded (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ W : Set (Euc d), IsBoundedPosOpen W → a / volRadius W ^ 2 ≤ dirichletEig W k) :
    a / volRadius U ^ 2 ≤ dirichletEig U k := by
  apply eig_of_bounded hd hU
  intro W hs hW
  have hp := radius_pos hW.isFiniteVolOpen
  exact (div_le_div_of_nonneg_left ha (by positivity)
    (pow_le_pow_left₀ hp.le (radius_mono hU hs) 2)).trans (h W hW)

/-- [Sums], p. 13, citing Henrot [29]. Here and below j d denotes
the first positive zero of J of order d/2 - 1. -/
def FaberKrahnBounded (j : ℕ → ℝ) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U →
    j d ^ 2 / volRadius U ^ 2 ≤ dirichletEig U 1

/-- [Sums], p. 13, citing Henrot [29], with the same first zero. -/
def KrahnSzegoBounded (j : ℕ → ℝ) : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U →
    (2 : ℝ) ^ (2 / (d : ℝ)) * j d ^ 2 / volRadius U ^ 2 ≤ dirichletEig U 2

theorem faberKrahn_of_bounded {j : ℕ → ℝ} (hf : FaberKrahnBounded j)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    j d ^ 2 / volRadius U ^ 2 ≤ dirichletEig U 1 :=
  radius_bound_of_bounded (by omega) hU 1 (sq_nonneg _) (fun _ => hf hd)

theorem krahnSzego_of_bounded {j : ℕ → ℝ} (hs : KrahnSzegoBounded j)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    (2 : ℝ) ^ (2 / (d : ℝ)) * j d ^ 2 / volRadius U ^ 2 ≤ dirichletEig U 2 :=
  radius_bound_of_bounded (by omega) hU 2 (by positivity) (fun _ => hs hd)

end PowerRanks
end Drum
