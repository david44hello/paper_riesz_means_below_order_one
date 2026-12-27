-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.PowerRanksHigher
public import Drum.Proofs.PowerRanksTwo
public import Drum.Proofs.PowerRanksNine

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

open PowerRanks

private theorem comparison_from_gain (heat : HeatComparison) (hcount : CountError)
    (cap : CappedGap) (hlog : LogCap) (iso : Cheeger) (hb : Blanchi)
    (hf : FirstRanks) (ht : PlaneGain) : DiscreteComparison := by
  intro d hd U hU k σ hk hs
  have hsub {s r : ℝ} (hr : 0 < r) (hs : 19 / 20 ≤ s) (hs' : s ≤ 1) :
      ComparisonAt U s (r ^ 2) := by
    exact lift_unit hd hU hr (by linarith)
      (unit_comparison_gain heat hcount cap hlog iso hb hf ht hd (dilate_open hU hr) hs hs')
  rcases le_total σ 1 with hσ | hσ
  · exact hsub hk hs hσ
  apply higher_order hf hd hU _ (k ^ 2) hσ
  intro E hE
  simpa only [Real.sq_sqrt hE.le] using hsub (Real.sqrt_pos.mpr hE)
    (by norm_num : (19 : ℝ) / 20 ≤ 1) le_rfl

/-- Theorem 7.1 via the six planar entries, as in the paper. -/
theorem discreteComparison_proof (heat : HeatComparison) (hcount : CountError)
    (cap : CappedGap) (hlog : LogCap) (iso : Cheeger) (hb : Blanchi)
    (hf : FirstRanks) (ht : PlaneTable) : DiscreteComparison :=
  comparison_from_gain heat hcount cap hlog iso hb hf (planeGain_of_table ht)

/-- Theorem 7.1 without a numerical table. The only external inputs are the
L¹ Poincaré inequality, Blanchi's Theorem 1 and the two low-rank bounds. -/
theorem discreteComparison_of_firstTwo (heat : HeatComparison) (hcount : CountError)
    (cap : CappedGap) (hlog : LogCap) (iso : Cheeger) (hb : BlanchiRanks)
    (hf : FirstTwo) : DiscreteComparison :=
  comparison_from_gain heat hcount cap hlog iso (blanchi_of_ranks hb)
    (firstRanks_of_two hf) (planeGain_of_two heat iso hb hf)

end Drum
end
