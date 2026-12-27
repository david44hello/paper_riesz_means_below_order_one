-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatExhaust
public import Drum.Proofs.KernelSurvival
public import Drum.Proofs.Profile
public import Drum.Proofs.Moving

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Moving

theorem brownian_data_of_points {d : ℕ} {q : Heat} {t : ℝ} (hd : 2 ≤ d)
    (hq : q ≠ .resolvent) (h : PointLaw d q) (ht : 0 < t) :
    Nonempty (BrownianData d q t) := by
  obtain ⟨R,hs⟩ := h.integrate hd hq t ht
  let P := R.toReflectedData hd hq ht hs
  refine ⟨⟨P.μ,P.prob,P.paths,P.moments,P.isotropic,?_,P.killing⟩⟩
  intro n hn
  have hm : AEMeasurable (fun p => width (points p none) n) P.μ := by
    have h0 : Measurable (fun p => sampleWidth none p n) := by
      apply Measurable.iSup
      intro j
      exact (show Continuous (fun p : Path d => -⟪p (sampleIndex none j),n⟫)
        by fun_prop).measurable
    refine h0.aemeasurable.congr ?_
    filter_upwards [P.paths] with p hp using width_as_sup hp.1 hp.2 _ _
  have H := projection_mean hq t
  rwa [← P.reflection n hn, integral_map hm (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable] at H


theorem brownian_from_points {d : ℕ} (hd : 2 ≤ d) (hm : PointLaw d .content)
    (hb : PointLaw d .trace) : Brownian d := by
  intro q hq t ht
  refine brownian_data_of_points hd hq ?_ ht
  cases q with
  | resolvent => exact (hq rfl).elim
  | trace => exact hb
  | content => exact hm

/-- A7 requires only the law for bridges. -/
theorem window_of_bridge (hj : HeatTraceComparison) (hs : SignedBound)
    (hb : ∀ d, 2 ≤ d → PointLaw d .trace) : WindowEnlargement := by
  choose F hF hL using normalCharts_proof
  exact movingWindow_trace hj hs
    (fun d hd t ht => brownian_data_of_points hd (by intro h; cases h) (hb d hd) ht) F hF hL

end Moving

end Drum
end
