-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedScale

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Recovering the entire constant vector

A smooth cutoff equal to one on a compact subset shows that the
variational loss tends to zero as the time tends to zero. This also
rules out escape of spectral mass to infinity. -/

private theorem finite_cutoff {ι : Type*} (s : Finset ι) (f : ι → Euc d → ℝ)
    (hf : ∀ i ∈ s, f i ∈ testFunctions U) (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) :
    ∃ v ∈ testFunctions U, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      ∀ x, (∃ i ∈ s, f i x = 1) → v x = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, (testFunctions U).zero_mem, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hg1, hg2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self ..)
    have hm : (f i * g) ∈ testFunctions U :=
      ⟨hfi.1.mul hg.1, hfi.2.1.mul_right, tsupport_mul_subset_left.trans hfi.2.2⟩
    refine ⟨_, (testFunctions U).sub_mem ((testFunctions U).add_mem hfi hg) hm, ?_, ?_⟩
    · intro x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      obtain ⟨ha, ha'⟩ := hb i x
      obtain ⟨hc, hc'⟩ := hg1 x
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hc')]
    · rintro x ⟨j, hj, he⟩
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [he]; ring
      rw [hg2 x ⟨j, hj, he⟩]
      ring

theorem smooth_cutoff (hU : IsOpen U) {K : Set (Euc d)} (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ v ∈ testFunctions U, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧ ∀ x ∈ K, v x = 1 := by
  have hr (x : K) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val r ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hku x.property))
  choose r hr hsub using hr
  let b (x : K) : ContDiffBump x.val := ⟨r x / 2, r x, half_pos (hr x), half_lt_self (hr x)⟩
  have ht (x : K) : (b x : Euc d → ℝ) ∈ testFunctions U :=
    ⟨(b x).contDiff, (b x).hasCompactSupport, by rw [(b x).tsupport_eq]; exact hsub x⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover (fun x : K => Metric.ball x.val (r x / 2))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr _))⟩)
  obtain ⟨v, hv, hv1, he⟩ := finite_cutoff s (fun i => b i) (fun i _ => ht i)
    (fun i _ => ⟨(b i).nonneg, (b i).le_one⟩)
  refine ⟨v, hv, hv1, fun x hx => ?_⟩
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs hx)
  exact he x ⟨i, hi, (b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hix)⟩

theorem loss_zero (hU : IsFiniteVolOpen U) : loss U 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (loss_nonneg U le_rfl)
  obtain ⟨K, hku, hk, he⟩ := hU.1.measurableSet.exists_isCompact_sdiff_lt hU.2.2.ne
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨v, hv, hb, h1⟩ := smooth_cutoff hU.1 hk hku
  refine (loss_le_cost le_rfl hv).trans ?_
  rw [cost, zero_mul, add_zero, zero_add]
  have hsq (x) : (1 - v x) ^ 2 ≤ 1 := by
    obtain ⟨h, h'⟩ := hb x
    nlinarith
  have hi : IntegrableOn (fun x => (1 - v x) ^ 2) U := by
    refine (integrableOn_const (C := (1 : ℝ)) hU.2.2.ne).mono'
      ((continuous_const.sub hv.1.continuous).pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq x
  have hz : (∫ x in K, (1 - v x) ^ 2) = 0 := by
    rw [setIntegral_congr_fun hk.measurableSet (g := fun _ => 0) (by
      intro x hx; simp [h1 x hx])]
    simp
  have ht : volume (U \ K) ≠ ⊤ := he.trans_le le_top |>.ne
  have hle := integral_mono (hi.mono_set (Set.sdiff_subset (t := K)))
    (integrableOn_const (C := (1 : ℝ)) ht) hsq
  rw [setIntegral_sdiff hk.measurableSet hi hku, hz, sub_zero, setIntegral_const,
    smul_eq_mul, mul_one] at hle
  exact hle.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he.le).trans_eq
    (ENNReal.toReal_ofReal hε.le))

theorem loss_zero_limit (hU : IsFiniteVolOpen U) :
    Tendsto (loss U) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hb.trans_le (loss_nonneg U (le_of_lt hs))
  · intro b hb
    have he : ∃ v ∈ testFunctions U, cost U 0 v < b := by
      by_contra! hn
      exact hb.not_ge ((le_loss hn).trans_eq (loss_zero hU))
    obtain ⟨v, hv, he⟩ := he
    have hc : Continuous (fun s => cost U s v) := by unfold cost; fun_prop
    filter_upwards [self_mem_nhdsWithin, ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds he)] with s hs h
    exact lt_of_le_of_lt (loss_le_cost (le_of_lt hs) hv) h

end Fixed
end Drum
end
