-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileRay

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Passing to the local model in the segment integral at good centers. -/

theorem norm_moment (hp : Projections d) :
    Integrable (fun z : Euc d => G z * ‖z‖) := by
  have hg := G_cont (d:=d)
  refine (hp.2.1.abs.add (hp.1.const_mul ((d:ℝ)+1))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (G_pos _).le (norm_nonneg _))]
  have h := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖-1)] :
    ‖z‖ ≤ 1 + ‖z‖^2) (G_pos z).le
  have hi := le_abs_self (lapG z)
  unfold lapG at *
  nlinarith

def Pattern (U : ℕ → Set (Euc d)) (b : Bool) (H : ℕ → Euc d → ℝ)
    (L : Euc d → ℝ → ℝ) : Prop :=
  (∀ i, Probe (H i)) ∧
  (∀ n, ‖n‖ = 1 → Measurable (L n) ∧ ∀ a : ℝ, 0 ≤ L n a ∧ L n a ≤ 1) ∧
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
  ∀ y n : ℕ → Euc d, ∀ e : Euc d, (∀ i, ‖n i‖ = 1) → Tendsto n atTop (𝓝 e) →
    Tendsto (fun i => flaw (U (k i)) (y i) (n i)) atTop (𝓝 0) →
  ∀ z : Euc d, 0 < ⟪z,e⟫ → ∀ l ∈ unitInterval,
    Tendsto (fun i => H (k i) (back b z (y i) l)) atTop (𝓝 (L e ((1-l)*⟪z,e⟫)))

def ideal (L : Euc d → ℝ → ℝ) (n : Euc d) :=
  ∫ t in Ioi (0:ℝ), (1-cdf t) * L n t

variable {U : ℕ → Set (Euc d)} {b : Bool} {H : ℕ → Euc d → ℝ} {L : Euc d → ℝ → ℝ}

theorem Q_limit (hp : Projections d) (h : Pattern U b H L) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {y n : ℕ → Euc d} {e : Euc d} (hn : ∀ i, ‖n i‖ = 1)
    (ht : Tendsto n atTop (𝓝 e)) (hf : Tendsto (fun i => flaw (U (k i)) (y i) (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => Q b (H (k i)) (y i) (n i)) atTop (𝓝 (ideal L e)) := by
  have he : ‖e‖ = 1 := tendsto_nhds_unique ht.norm
    (by simp_rw [hn]; exact tendsto_const_nhds)
  obtain ⟨hme,hbe⟩ := h.2.1 e he
  unfold Q ideal
  rw [← projected_ray hp he hme hbe]
  refine tendsto_integral_of_dominated_convergence _
    (fun i => (Q_int hp (h.1 (k i)) (hn i) b (y i)).aestronglyMeasurable)
    (norm_moment hp) ?_ ?_
  · intro i
    refine Eventually.of_forall fun z => ?_
    have ha := (h.1 (k i)).avg_nn b (y i) z
    have hb := (h.1 (k i)).avg_le b (y i) z
    have hg := (G_pos z).le
    have h0 := mul_nonneg hg (le_max_right ⟪z,n i⟫ 0)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 ha)]
    refine (mul_le_of_le_one_right h0 hb).trans (mul_le_mul_of_nonneg_left (max_le ?_
      (norm_nonneg _)) hg)
    simpa only [hn,mul_one] using (le_abs_self _).trans (abs_real_inner_le_norm z (n i))
  · refine Eventually.of_forall fun z => ?_
    have hd : Tendsto (fun i => ⟪z,n i⟫) atTop (𝓝 ⟪z,e⟫) := tendsto_const_nhds.inner ht
    have hd' := (hd.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (G z)
    by_cases hz : 0 < ⟪z,e⟫
    · refine hd'.mul ?_
      have hi : Integrable (fun _ : ℝ => (1:ℝ)) intervalVol :=
        integrableOn_const (by simp [unitInterval])
      exact tendsto_integral_of_dominated_convergence _
        (fun i => ((h.1 (k i)).avg_int b (y i) z).aestronglyMeasurable)
        hi (fun i => Eventually.of_forall fun _ => (h.1 _).abs_le _)
        ((ae_restrict_mem measurableSet_Ioc).mono (fun l hl => h.2.2 k hk y n e hn ht hf z hz l hl))
    · rw [max_eq_right (not_lt.mp hz),mul_zero,zero_mul]
      rw [max_eq_right (not_lt.mp hz),mul_zero] at hd'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd' ?_ ?_
      · intro i
        exact mul_nonneg (mul_nonneg (G_pos _).le (le_max_right _ _)) ((h.1 _).avg_nn _ _ _)
      · intro i
        exact mul_le_of_le_one_right (mul_nonneg (G_pos _).le (le_max_right _ _))
          ((h.1 _).avg_le _ _ _)

theorem Q_uniform (hp : Projections d) (ho : ∀ i, IsOpen (U i)) (h : Pattern U b H L)
    {J : Euc d → ℝ} (hc : Continuous J) (he : ∀ e, ‖e‖ = 1 → ideal L e = J e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ y n : Euc d, ‖n‖ = 1 →
      flaw (U i) y n < δ → |Q b (H i) y n - J n| < ε := by
  by_contra hbad
  simp only [eventually_atTop] at hbad
  push Not at hbad
  choose k hk y n hn hf herr using
    fun j : ℕ => hbad (1/((j:ℝ)+1)) (by positivity) j
  obtain ⟨e,he',ψ,hψ,ht⟩ := (isCompact_sphere (0:Euc d) 1).tendsto_subseq
    (x := n) (fun i => by simpa using hn i)
  have hv : ‖e‖ = 1 := by simpa using he'
  have ht' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hfl : Tendsto (fun i => flaw (U (k i)) (y i) (n i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => flaw_nonneg hp (ho _) (hn i) _) (fun i => (hf i).le)
  have hq := Q_limit hp h (ht'.comp hψ.tendsto_atTop) (y := y ∘ ψ) (n := n ∘ ψ)
    (fun i => hn _) ht (hfl.comp hψ.tendsto_atTop)
  rw [he e hv] at hq
  have ha := (hq.sub ((hc.tendsto _).comp ht)).abs
  rw [sub_self,abs_zero] at ha
  obtain ⟨i,hi⟩ := (ha.eventually (gt_mem_nhds hε)).exists
  exact (herr (ψ i)).not_gt hi

end Profile
end Drum
end
