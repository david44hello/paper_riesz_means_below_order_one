-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SharedHeat

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Moving
open HeatDomain (dirichletUpperBounds eigenvalue)

/-- A finite-dimensional space of tests on the union lies in every sufficiently
large stage, since the compact supports of a basis do. -/
theorem eventually_le_testFunctions_open_exhaust {d : ℕ}
    {U : Set (Euc d)} {V : ℕ → Set (Euc d)}
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : ⋃ n, V n = U)
    {W : Submodule ℝ (Euc d → ℝ)} [FiniteDimensional ℝ W]
    (hW : W ≤ HeatDomain.testFunctions U) :
    ∀ᶠ n in atTop, W ≤ HeatDomain.testFunctions (V n) := by
  let b := Module.finBasis ℝ W
  have hb (i : Fin (Module.finrank ℝ W)) :
      ∀ᶠ n in atTop, (b i : Euc d → ℝ) ∈ HeatDomain.testFunctions (V n) := by
    obtain ⟨hs, hc, ht⟩ := hW (b i).property
    obtain ⟨N, hN⟩ := hc.isCompact.elim_directed_cover V ho
      (by rw [hu]; exact ht) hm.directed_le
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨hs, hc, hN.trans (hm hn)⟩
  filter_upwards [Filter.eventually_all.mpr hb] with n hn
  have htop : (⊤ : Submodule ℝ W) ≤ (HeatDomain.testFunctions (V n)).comap W.subtype := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hn i
  intro u hu'
  exact htop (show (⟨u, hu'⟩ : W) ∈ (⊤ : Submodule ℝ W) by simp)

/-- The heat trace converges along an increasing open exhaustion of a
finite-volume open set. -/
theorem trace_open_exhaust {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} {V : ℕ → Set (Euc d)}
    (hU : IsFiniteVolOpen U) (hV : ∀ n, IsFiniteVolOpen (V n)) (hm : Monotone V)
    (hu : ⋃ n, V n = U) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => heatTrace (V n) t) atTop (𝓝 (heatTrace U t)) := by
  have hd' : 1 ≤ d := by omega
  have hne := nonempty_of_measure_ne_zero hU.2.1.ne'
  have hsub (n : ℕ) : V n ⊆ U := hu ▸ subset_iUnion V n
  have hle (n k : ℕ) : eigenvalue U k ≤ eigenvalue (V n) k :=
    HeatDomain.eigenvalue_mono_domain hd' (hV n).1
      (nonempty_of_measure_ne_zero (hV n).2.1.ne') (hsub n) k
  -- Each admissible bound on U eventually holds with the same trial space.
  have hlim (k : ℕ) : Tendsto (fun n => eigenvalue (V n) k) atTop (𝓝 (eigenvalue U k)) := by
    refine tendsto_order.mpr
      ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hle n k), ?_⟩
    intro b hb
    obtain ⟨m, hmU, hmb⟩ := exists_lt_of_csInf_lt (HeatDomain.tests_available hd' hU.1 hne k) hb
    obtain ⟨W, hW, hdim, hE⟩ := hmU
    let : FiniteDimensional ℝ W :=
      Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.succ_pos k)
    filter_upwards [eventually_le_testFunctions_open_exhaust (fun n => (hV n).1) hm hu hW]
      with n hn
    have hmV : m ∈ dirichletUpperBounds (V n) k := ⟨W, hn, hdim, hE⟩
    exact (HeatDomain.eigenvalue_le_of_mem hmV (fun _ h => HeatDomain.bound_nonneg h)).trans_lt hmb
  -- The summable heat series on U dominates the series at every stage.
  have hs := (HeatDomain.hasSum_heatTrace hd' hU.1 hne hU.2.2.ne ht).summable
  have he (S : Set (Euc d)) (hS : IsFiniteVolOpen S) :
      heatTrace S t = ∑' k, Real.exp (-t * eigenvalue S k) :=
    ite_eq_right (not_empty hS)
  rw [he U hU]
  simp_rw [fun n => he (V n) (hV n)]
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · exact fun k => ((hlim k).const_mul (-t)).rexp
  · refine Eventually.of_forall fun n k => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hle n k) (neg_nonpos.mpr ht.le))

end Moving

end Drum
end
