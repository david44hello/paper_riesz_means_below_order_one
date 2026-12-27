-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatLocal
public import Drum.Proofs.HeatTop
public import Drum.Proofs.Polar
public import Drum.Proofs.Arrange

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier Rearrange
variable {d : ℕ} {U : Set (Euc d)}

/-- Test the tangent to the heat exponential at the first ball eigenvalue.
Both errors are smaller than linear in time because the support of each
test is compactly contained in its open set. No smoothness of the
rearranged function is needed. -/
theorem compare_energy (hd : 2 ≤ d) (hU : IsBoundedPosOpen U)
    (hb : BallComparison d) {f : Euc d → ℝ} (hf : f ∈ testFunctions U) :
    dirichletEig0 (equalVolBall U) 0 * mass f ≤ energy f := by
  let B := equalVolBall U
  let q := dirichletEig0 B 0
  have hfin : IsFiniteVolOpen U := ⟨hU.1,hU.2.2,hU.2.1.measure_lt_top⟩
  have hr := PowerRanks.radius_pos hfin
  have hB : HeatDomain.RegularData B :=
    ⟨by omega, Metric.isOpen_ball,Metric.isBounded_ball,0,Metric.mem_ball_self hr⟩
  obtain ⟨g,hg,hs,hu,hm,hcmp⟩ := hb hU f hf
  obtain ⟨F,hF,df⟩ := compare_local hd hU.1 hf.1.continuous hf.2.1 hf.2.2
  obtain ⟨G,hG,dg⟩ := compare_local hd hB.isOpen hg hs hu
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun t : ℝ => Real.exp (-t*q) * (q*mass f - energy f))
      (𝓝[>] 0) (𝓝 (q*mass f - energy f)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp
      (hid.neg.mul_const q)).mul_const (q*mass f - energy f)
  have hge : q*mass f - energy f ≤ 0+0 := by
    apply le_of_tendsto_of_tendsto hl (hF.add hG)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hlb := tangent_all hd hfin t ht' q f hf
    have hub := compact_upper hB ht' hg hs hu
    rw [hm] at hub
    have hcomp := hcmp (radial d t) (by unfold radial;fun_prop) (radial_decreases d ht')
      (fun _ _ => by unfold radial; positivity)
    have hf' := (abs_le.mp (df t ht')).1
    have hg' := (abs_le.mp (dg t ht')).2
    change _ ≤ Real.exp (-t*q) * mass f at hub
    rw [← add_div, le_div_iff₀ ht']
    linarith only [hlb, hub, hcomp, hf', hg']
  rw [add_zero] at hge
  exact sub_nonneg.mp (by linarith only [hge] : 0 ≤ energy f - q*mass f)

theorem faber_of_rearrangement (hb : ∀ d, 2 ≤ d → BallComparison d) :
    PowerRanks.FaberKrahnBalls := by
  intro d hd U hU
  have hne := nonempty_of_measure_ne_zero hU.2.2.ne'
  apply le_csInf (eigSet_nonempty (by omega : 1 ≤ d) hU.1 hne 0)
  rintro r ⟨V,hV,hk,h⟩
  have hv : V ≠ ⊥ := by intro he; rw [he] at hk; simp at hk
  obtain ⟨v,hv',hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  exact le_of_mul_le_mul_right ((compare_energy hd hU (hb d hd) (hV hv')).trans (h v hv'))
    (Projection.coreMassPos (hV hv') hn)

/-- The first eigenvalue on each bounded open set is at least that on
the ball of the same volume. -/
theorem faber : PowerRanks.FaberKrahnBalls :=
  faber_of_rearrangement fun _ hd => ball_comparison hd (polarization hd)

end HeatCore

end Drum
end
