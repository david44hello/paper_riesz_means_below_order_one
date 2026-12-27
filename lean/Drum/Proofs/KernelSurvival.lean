-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatComplete
public import Drum.Proofs.SharedHeat
public import Drum.Proofs.Killing

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Moving
variable {d : ℕ}
open Barrier HeatCore UpperTrial

/-- The analytic kernel constructed in the library satisfies every
spectral condition in the pointwise survival formula. -/
theorem spectral_kernel (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    SpectralKernel U (HeatDomain.kernel U) := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨b,v,hm,hv⟩ := makeSmoothRealModes hd' hU
  have hX : ObstacleTrial.Expansion U v := hm.expansion hd' hU
  have hV : ∀ i, OnSet U (v i) := fun i => ⟨(hm.rep i).lp,hm.off i⟩
  have hk := HeatCore.facts hd hU
  have h0 := initialValues_of_bounds hU hk (on_ball hd hU) (tail hd U)
  have ha := basis_action hd hU hk (tangent_all hd hU) hm
  have he := point_action hd hU hk h0 ha hV hv
  refine ⟨fun t ht x => (hk.rows t ht x).1, hk.symm, hk.compose, v, ?_, he⟩
  exact ⟨fun i => ⟨(hm.rep i).lp, hm.off i, hv i⟩, hm.orth_real,
    fun _ hf hs => hm.complete hd' hU hf hs, fun f hf => (hX.2 f hf).2, hX.core hd' hU⟩

/-- Integrate the pointwise formula. The normalization of the bridge uses
the spectral trace, and the content uses the resolving measure of one. -/
theorem PointSurvival.integrate {μ : Measure (Path d)} {q : Heat} {t : ℝ}
    (hs : PointSurvival μ q t) (hd : 2 ≤ d) (hq : q ≠ .resolvent) (ht : 0 < t) :
    BallSurvival μ q t := by
  intro c r hr n
  let U := ⋃ i ≤ n, Metric.ball (c i) (r i)
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hb : Bornology.IsBounded U :=
    (Bornology.isBounded_biUnion (f := fun i => Metric.ball (c i) (r i))
      (Set.finite_Iic n)).mpr (fun _ _ => Metric.isBounded_ball)
  have hn : U.Nonempty :=
    ⟨c 0, mem_iUnion₂.mpr ⟨0, Nat.zero_le n, Metric.mem_ball_self (hr 0)⟩⟩
  have hU : IsFiniteVolOpen U := ⟨ho, ho.measure_pos volume hn, hb.measure_lt_top⟩
  have he := hs c r hr n _ (spectral_kernel hd hU)
  refine (setIntegral_congr_fun ho.measurableSet he).trans ?_
  have hd' : 1 ≤ d := by omega
  cases q with
  | resolvent => exact (hq rfl).elim
  | trace =>
    change (∫ x in U, (4 * Real.pi * t) ^ ((d : ℝ) / 2) * HeatDomain.kernel U t x x) =
      vol U - traceLoss U t
    rw [traceLoss, sub_sub_cancel, integral_const_mul]
    exact congrArg (fun a => (4 * Real.pi * t) ^ ((d : ℝ) / 2) * a)
      (HeatDomain.heatTrace_eq_integral hd' ho hU.2.2.ne ht).symm
  | content =>
    change (∫ x in U, ∫ y, HeatDomain.kernel U t x y) = vol U - contentLoss U t
    have hi : Integrable (HeatDomain.kernelPair U t) (volume.prod volume) :=
      HeatDomain.integrable_kernelPair ho hU.2.2.ne ht
    rw [show vol U - contentLoss U t = ∫ w, HeatDomain.kernelPair U t w from
        HeatDomain.heat_content hd' ho hn hU.2.2.ne ht,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp only [HeatDomain.kernel_supported (U := U) (x := x) (fun h => hx h.1),
          integral_zero])]
    exact (integral_prod _ hi).symm

theorem PointLaw.integrate {q : Heat} (h : PointLaw d q) (hd : 2 ≤ d)
    (hq : q ≠ .resolvent) : BallLaw d q := by
  intro t ht
  obtain ⟨P,hs⟩ := h t ht
  exact ⟨P,hs.integrate hd hq ht⟩

end Moving
end Drum
end
