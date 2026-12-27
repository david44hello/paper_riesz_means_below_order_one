-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Apply the comparison to each point in the truncated half-space hypothesis.
module
public import Drum.Defs.Claims
public import HeatDomain.Truncated

public section
namespace Drum

theorem truncated_diagonal {d : ℕ} (hd : 1 ≤ d) {S K : Set (Euc d)}
    (ho : IsOpen S) {t δ L : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hL : 0 < L)
    (h : TruncatedHalfSpace S K L δ) {x : Euc d} (hx : x ∈ K) :
    (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * (1 - Real.exp (-(δ ^ 2) / t)) -
      HeatDomain.exitCost d L t ≤ HeatDomain.kernel S t x x := by
  obtain ⟨n, hn, hb⟩ := h x hx
  exact HeatDomain.truncated_halfSpace hd ho ht hδ hL n hn hb

end Drum
