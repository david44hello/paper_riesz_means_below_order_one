-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedAverage

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Directional variation as a support function -/

abbrev Probe (d : ℕ) := {f : Euc d → ℝ // Test f ∧ ∀ x, |f x| ≤ 1}

def nullProbe (d : ℕ) : Probe d :=
  ⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩

def directional (U : Set (Euc d)) (z : Euc d) : ℝ :=
  sSup (Set.range fun f : Probe d => ⟪z, moment U f.val⟫)

theorem directional_le {z : Euc d} {a : ℝ}
    (H : ∀ f : Probe d, ⟪z, moment U f.val⟫ ≤ a) : directional U z ≤ a := by
  apply csSup_le ⟨_, Set.mem_range_self (nullProbe d)⟩
  rintro _ ⟨f, rfl⟩
  exact H f

theorem directional_bound (hv : variation U < ⊤) (z : Euc d) :
    directional U z ≤ ‖z‖ * (variation U).toReal :=
  directional_le fun f =>
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (moment_bound_one hv f.property.1 f.property.2) (norm_nonneg _)))

theorem le_directional (hv : variation U < ⊤) (z : Euc d) (f : Probe d) :
    ⟪z, moment U f.val⟫ ≤ directional U z := by
  refine le_csSup ⟨‖z‖ * (variation U).toReal, ?_⟩ (Set.mem_range_self f)
  rintro _ ⟨g, rfl⟩
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (moment_bound_one hv g.property.1 g.property.2) (norm_nonneg _)))

theorem directional_nonneg (hv : variation U < ⊤) (z : Euc d) : 0 ≤ directional U z := by
  have h := le_directional hv z (nullProbe d)
  rw [moment_dot _ (nullProbe d).property.1] at h
  simpa [nullProbe] using h

theorem directional_continuous (hv : variation U < ⊤) : Continuous (directional U) := by
  have he (z w : Euc d) :
      directional U z - directional U w ≤ (variation U).toReal * dist z w := by
    rw [sub_le_iff_le_add]
    apply directional_le
    intro f
    have h := (le_directional hv (z - w) f).trans (directional_bound hv _)
    rw [inner_sub_left, mul_comm, ← dist_eq_norm] at h
    exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (le_directional hv w f))
  have hl : LipschitzWith ⟨(variation U).toReal, ENNReal.toReal_nonneg⟩ (directional U) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨he z w, (dist_comm w z) ▸ he w z⟩
  exact hl.continuous

variable {s : Finset (Euc d)} {p : Euc d → Euc d → ℝ}

def approxDir (U : Set (Euc d)) (s : Finset (Euc d)) (p : Euc d → Euc d → ℝ)
    (z : Euc d) : ℝ := ∑ i ∈ s, |⟪z, moment U (p i)⟫|

theorem approxDir_continuous (U : Set (Euc d)) (s : Finset (Euc d)) (p : Euc d → Euc d → ℝ) :
    Continuous (approxDir U s p) := by unfold approxDir; fun_prop

theorem approxDir_integral (hd : 0 < d) (U : Set (Euc d)) (s : Finset (Euc d))
    (p : Euc d → Euc d → ℝ) :
    (∫ z in ball d, approxDir U s p z) = beta d * ∑ i ∈ s, ‖moment U (p i)‖ := by
  unfold approxDir
  rw [integral_finsetSum s (fun i _ => int_ball (by fun_prop)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => avg_dot hd _

theorem Weights.approxDir_le (hp : Weights s p) (hv : variation U < ⊤) (z : Euc d) :
    approxDir U s p z ≤ directional U z := by
  let a (i : Euc d) : ℝ := if 0 ≤ ⟪z, moment U (p i)⟫ then 1 else -1
  have ha (i) : |a i| = 1 := by unfold a; split <;> simp
  have hb (x : Euc d) : |∑ i ∈ s, a i * p i x| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (hp.total x))
    intro i hi
    rw [abs_mul, ha, one_mul, abs_of_nonneg (hp.nonneg i hi x)]
  have h := le_directional hv z ⟨_, hp.reconstruct a, hb⟩
  dsimp only at h
  rw [hp.reconstruct_moment a U, inner_sum] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [real_inner_smul_right]
  unfold a
  split
  · simp [abs_of_nonneg ‹_›]
  · simp [abs_of_neg (lt_of_not_ge ‹_›)]

theorem directional_integral_lower (hd : 0 < d) (hv : variation U < ⊤) :
    beta d * (variation U).toReal ≤ ∫ z in ball d, directional U z := by
  have hb := beta_pos hd
  rw [mul_comm, ← le_div_iff₀ hb]
  apply variation_le_of_weights hv (div_nonneg (integral_nonneg (directional_nonneg hv)) hb.le)
  intro s p hp
  rw [le_div_iff₀ hb, mul_comm, ← approxDir_integral hd U s p]
  exact integral_mono (int_ball (approxDir_continuous U s p)) (int_ball (directional_continuous hv))
    (hp.approxDir_le hv)

theorem Weights.dot_le (hp : Weights s p) (hv : variation U < ⊤) (f : Probe d) {δ : ℝ}
    (hδ : 0 < δ) (he : ∀ x, |f.val x - ∑ i ∈ s, f.val i * p i x| ≤ δ)
    {z : Euc d} (hz : ‖z‖ ≤ 1) :
    ⟪z, moment U f.val⟫ ≤ δ * (variation U).toReal + approxDir U s p z := by
  have hm := hp.error_bound hv f.property.1 hδ he
  have hsum := (le_abs_self _).trans ((abs_real_inner_le_norm z _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hm))
  rw [inner_sub_right, inner_sum, sub_le_iff_le_add] at hsum
  refine hsum.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
  rw [real_inner_smul_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (f.property.2 i)

theorem directional_approx (hv : variation U < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s p, Weights s p ∧ ∀ z ∈ ball d,
      directional U z ≤ δ + δ * (variation U).toReal + approxDir U s p z := by
  let O (f : Probe d) := {z : Euc d | directional U z < δ + ⟪z, moment U f.val⟫}
  have ho (f) : IsOpen (O f) :=
    isOpen_lt (directional_continuous hv) (continuous_const.add (by fun_prop))
  have hc : Metric.closedBall (0 : Euc d) 1 ⊆ ⋃ f, O f := by
    intro z _
    by_contra hn
    have h : directional U z ≤ directional U z - δ := by
      apply directional_le
      intro f
      have hm : z ∉ O f := fun hz => hn (mem_iUnion.mpr ⟨f, hz⟩)
      change ¬ directional U z < δ + ⟪z, moment U f.val⟫ at hm
      linarith
    linarith
  obtain ⟨a, ha⟩ := (isCompact_closedBall _ _).elim_finite_subcover O ho hc
  obtain ⟨s, p, hp, he⟩ := approximate_family (f := fun i : a => i.val.val)
    (fun i => i.val.property.1) hδ
  refine ⟨s, p, hp, fun z hz => ?_⟩
  obtain ⟨f, hf, hz'⟩ := mem_iUnion₂.mp (ha (Metric.ball_subset_closedBall hz))
  have hn : ‖z‖ ≤ 1 := by simpa [ball, Metric.mem_ball] using (Metric.mem_ball.mp hz).le
  rw [add_assoc]
  exact le_trans (le_of_lt hz') (add_le_add le_rfl (hp.dot_le hv f hδ (he ⟨f, hf⟩) hn))

theorem directional_integral (hd : 0 < d) (hv : variation U < ⊤) :
    (∫ z in ball d, directional U z) = beta d * (variation U).toReal := by
  refine le_antisymm ?_ (directional_integral_lower hd hv)
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := ((h0.add (h0.mul_const (variation U).toReal)).const_mul
    (vol (ball d))).add_const (beta d * (variation U).toReal)
  rw [zero_mul, add_zero, mul_zero, zero_add] at hlim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s, p, hp, he⟩ := directional_approx hv hδ
  have hi := int_ball (approxDir_continuous U s p)
  have hj := int_ball (f := fun _ : Euc d => δ + δ * (variation U).toReal) continuous_const
  refine le_trans (integral_mono_ae (int_ball (directional_continuous hv)) (hj.add hi)
    ((ae_restrict_mem (s := ball d) measurableSet_ball).mono he)) ?_
  simp only [Pi.add_apply]
  rw [integral_add hj hi, setIntegral_const, smul_eq_mul, approxDir_integral hd]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp.sum_norm_le hv) (beta_pos hd).le)

end Fixed
end Drum
end
