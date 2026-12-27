-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsFractional
public import Drum.Proofs.RecordsRounding
public import Drum.Proofs.PowerRanksVolume

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records

/-- The scalar condition in Section 7 evaluated at b = (2/5) x^(-1/d). -/
theorem predict_scalar {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    2 / 5 * x ^ (-(1:ℝ)/d) +
      PowerRanks.coef d x * (2 / 5 * x ^ (-(1:ℝ)/d)) ^ 2 ≤ 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < d := by linarith
  have hp := zero_lt_one.trans_le hx
  have hx' : x ^ (-(1:ℝ)/d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le)
  have hc : 3 * ((d:ℝ)+2)/(d:ℝ)^2 ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he : x ^ (2/(d:ℝ)) * (x ^ (-(1:ℝ)/d)) ^ 2 = 1 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    push_cast
    rw [show 2/(d:ℝ) + -1/d*2 = 0 by ring,Real.rpow_zero]
  unfold PowerRanks.coef
  rw [mul_pow, mul_mul_mul_comm, he, mul_one]
  linarith

theorem predict_loss (iso : PowerRanks.Cheeger) : PredictLoss := by
  intro d hd U hU x hx
  have hp := zero_lt_one.trans_le hx
  exact PowerRanks.volume_predict_bound iso hd hU hp (by positivity) (predict_scalar hd hx)

end Records

/-- Section 9. The only geometric input beyond the three comparisons is the
L¹ Poincaré inequality already used by the volume estimate in Section 7. -/
theorem rankBlocks_proof (heat : HeatComparison) (cb : StrictCountBound)
    (disc : DiscreteComparison) (iso : PowerRanks.Cheeger) : RankBlocks :=
  Records.assemble heat cb disc (Records.predict_loss iso) (Records.fractional heat)
    Records.rounding_bound

end Drum
end
