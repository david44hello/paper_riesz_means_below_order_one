-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatGlobal
public import Drum.Proofs.HeatInitial
public import Drum.Proofs.HeatPoint
public import Drum.Proofs.HeatSaturation
public import Drum.Proofs.UpperTrialSmooth

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier UpperTrial

/-- An interior smooth basis for every open set of finite positive volume.
The spectral identity holds at every point, including compact sets of
zero volume. -/
theorem smoothHeatBasis : BasisLaw heatDiagonal := by
  intro d hd S hS
  have hd' : 1 ≤ d := by omega
  obtain ⟨b,v,hm,hv⟩ := makeSmoothRealModes hd' hS
  have hX : ObstacleTrial.Expansion S v := hm.expansion hd' hS
  have hV : ∀ i, OnSet S (v i) := fun i => ⟨(hm.rep i).lp,hm.off i⟩
  have hk := facts hd hS
  have h0 := initialValues_of_bounds hS hk (on_ball hd hS) (tail hd S)
  have ha := basis_action hd hS hk (tangent_all hd hS) hm
  have he := point_action hd hS hk h0 ha hV hv
  refine ⟨v,hX,hV,fun _ hf => hm.complete hd' hS hf.1 hf.2,
    ?_,interior_of_expansion hd hS hX hv⟩
  intro t ht x
  obtain ⟨hr,hdg⟩ := hk.rows (t/2) (half_pos ht) x
  have h := hm.complete hd' hS hr.1 hr.2
  rw [hdg, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  refine h.congr_fun fun j => ?_
  have hpt := he _ (half_pos ht) j x
  unfold applyHeat at hpt
  rw [hpt, mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf

end HeatCore

end Drum
end
