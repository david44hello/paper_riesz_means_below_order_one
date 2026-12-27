-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Killing
public import Drum.Proofs.OpenTrace
public import Drum.Proofs.OpenContent

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace Moving

/-- Both heat deficits converge on arbitrary increasing open exhaustions.
The heat content uses convergence of the trace at twice the time. -/
theorem heatExhaustion {d : ℕ} (hd : 2 ≤ d) {q : Heat} (hq : q ≠ .resolvent)
    {t : ℝ} (ht : 0 < t) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (V : ℕ → Set (Euc d)) (hV : ∀ n, IsFiniteVolOpen (V n)) (hm : Monotone V)
    (hu : (⋃ n, V n) = U) :
    Tendsto (fun n => q.value (V n) t) atTop (𝓝 (q.value U t)) := by
  have hv := vol_tendsto_of_exhaustion hm hu hU.2.2
  cases q with
  | resolvent => exact (hq rfl).elim
  | trace =>
    exact hv.sub ((trace_open_exhaust hd hU hV hm hu ht).const_mul
      ((4 * Real.pi * t) ^ ((d : ℝ) / 2)))
  | content =>
    have ht2 := trace_open_exhaust hd hU hV hm hu (mul_pos zero_lt_two ht)
    have hl := content_open_exhaust hd hU hV hm hu ht ht2
    simpa only [Heat.value, sub_sub_cancel] using hv.sub hl

/-- Recover the radius moment from the projected maxima. The integrated
survival hypothesis is needed only on finite unions of balls. -/
def ReflectionData.toReflectedData {d : ℕ} {q : Heat} {t : ℝ}
    (P : ReflectionData d q t) (hd : 2 ≤ d) (hq : q ≠ .resolvent) (ht : 0 < t)
    (hs : BallSurvival P.μ q t) : ReflectedData d q t := by
  letI := P.prob
  exact ⟨P.μ, P.prob, P.paths, radius_moments hd hq ht P.paths P.reflection,
    P.isotropic, P.reflection, fun U hU =>
    hs.killing (P.paths.mono fun _ hp => hp.1) hU (heatExhaustion hd hq ht hU)⟩

end Moving
end Drum
end
