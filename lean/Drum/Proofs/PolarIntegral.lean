-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RearrangeDefs
public import Drum.Proofs.PolarSort

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Rearrange
variable {d : ℕ}

namespace Polar

namespace Mirror

variable (S : Mirror d) {f g : Euc d → ℝ}

/-- Sum over the two reflected points. A fixed point is counted twice. -/
def pairSum (f : Euc d → ℝ) (x : Euc d) : ℝ := f x + f (S.σ x)

theorem emb : MeasurableEmbedding S.σ := by
  let e : Euc d ≃ᵐ Euc d :=
    { toFun := S.σ
      invFun := S.σ
      left_inv := S.inv
      right_inv := S.inv
      measurable_toFun := S.mp.measurable
      measurable_invFun := S.mp.measurable }
  exact e.measurableEmbedding

theorem pair_integrable (hf : Integrable f) : Integrable (S.pairSum f) :=
  hf.add ((S.mp.integrable_comp_emb S.emb).mpr hf)

theorem integral_pair (hf : Integrable f) :
    ∫ x, S.pairSum f x = (∫ x, f x) + ∫ x, f x := by
  have hr : Integrable (fun x => f (S.σ x)) := (S.mp.integrable_comp_emb S.emb).mpr hf
  unfold pairSum
  rw [integral_add hf hr, S.mp.integral_comp S.emb]

theorem pair_mono (h : ∀ x, ‖x‖ ≤ ‖S.σ x‖ → S.pairSum f x ≤ S.pairSum g x) :
    S.pairSum f ≤ S.pairSum g := by
  intro x
  rcases le_total ‖x‖ ‖S.σ x‖ with hx | hx
  · exact h x hx
  · have hh := h (S.σ x) (by rwa [S.inv x])
    simpa only [pairSum, S.inv x, add_comm] using hh

theorem integral_le_of_pair (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x, ‖x‖ ≤ ‖S.σ x‖ → S.pairSum f x ≤ S.pairSum g x) :
    ∫ x, f x ≤ ∫ x, g x := by
  have hi := integral_mono (S.pair_integrable hf) (S.pair_integrable hg) (S.pair_mono h)
  rw [S.integral_pair hf, S.integral_pair hg] at hi
  linarith

theorem integral_lt_of_pair (hf : Integrable f) (hg : Integrable g)
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x, ‖x‖ ≤ ‖S.σ x‖ → S.pairSum f x ≤ S.pairSum g x)
    {x : Euc d} (hx : S.pairSum f x < S.pairSum g x) :
    ∫ z, f z < ∫ z, g z := by
  have hc : Continuous (S.pairSum g - S.pairSum f) :=
    (cg.add (cg.comp S.iso.continuous)).sub (cf.add (cf.comp S.iso.continuous))
  have hi := (S.pair_integrable hg).sub (S.pair_integrable hf)
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hc hi
    (fun z => sub_nonneg.mpr (S.pair_mono h z)) (x := x) (sub_pos.mpr hx).ne'
  simp only [Pi.sub_apply] at hpos
  rw [integral_sub (S.pair_integrable hg) (S.pair_integrable hf),
    S.integral_pair hg, S.integral_pair hf] at hpos
  linarith

/-- Sorting preserves the integral of every integrable function of the values. -/
theorem sort_integral (g : Euc d → ℝ) (φ : ℝ → ℝ)
    (hg : Integrable (fun x => φ (g x))) (hs : Integrable (fun x => φ (S.sort g x))) :
    (∫ x, φ (S.sort g x)) = ∫ x, φ (g x) := by
  have he : S.pairSum (fun x => φ (S.sort g x)) = S.pairSum (fun x => φ (g x)) := by
    funext x
    dsimp only [pairSum]
    rcases S.sort_perm g x with hh | hh
    · rw [hh.1, hh.2]
    · rw [hh.1, hh.2, add_comm]
  have hi := S.integral_pair hs
  rw [he, S.integral_pair hg] at hi
  linarith

end Mirror

/-- The regularity and common support bound needed for the integral estimates. -/
structure OnBall (R : ℝ) (g : Euc d → ℝ) : Prop where
  cont : Continuous g
  off : ∀ x, R ≤ ‖x‖ → g x = 0

variable {R : ℝ} {g : Euc d → ℝ}

theorem OnBall.integrable (hg : OnBall R g) : Integrable g := by
  apply hg.cont.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) R) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hg.off _ hx.le

theorem OnBall.sq (hg : OnBall R g) : Integrable (fun x => (g x) ^ 2) :=
  OnBall.integrable (R := R) ⟨hg.cont.pow 2, fun x hx => by simp [hg.off x hx]⟩

theorem OnBall.weighted (hg : OnBall R g) : Integrable (fun x => ‖x‖ * g x) :=
  OnBall.integrable (R := R)
    ⟨continuous_norm.mul hg.cont, fun x hx => by simp [hg.off x hx]⟩

def mark (r : ℝ) : ℝ := if r ≠ 0 then 1 else 0

theorem OnBall.support_integral (hg : OnBall R g) :
    Integrable (fun x => mark (g x)) ∧
      (∫ x, mark (g x)) = vol (Function.support g) := by
  have hm : MeasurableSet (Function.support g) := by
    exact (show IsOpen (Function.support g) from isOpen_ne_fun hg.cont continuous_const).measurableSet
  have hsub : Function.support g ⊆ Metric.closedBall (0 : Euc d) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h => hx (hg.off x h)
  have hfin : volume (Function.support g) ≠ ⊤ :=
    measure_ne_top_of_subset hsub (isCompact_closedBall _ _).measure_lt_top.ne
  have he : (fun x => mark (g x)) = (Function.support g).indicator (1 : Euc d → ℝ) := by
    funext x
    simp [mark, Set.indicator, Function.mem_support]
  rw [he]
  exact ⟨(integrable_indicator_iff hm).mpr (integrableOn_const hfin), integral_indicator_one hm⟩

namespace Mirror

variable (S : Mirror d)

theorem sort_vol (hg : OnBall R g) (hs : OnBall R (S.sort g)) :
    vol (Function.support (S.sort g)) = vol (Function.support g) := by
  rw [← hs.support_integral.2, ← hg.support_integral.2]
  exact S.sort_integral g mark hg.support_integral.1 hs.support_integral.1

theorem sort_mass (hg : OnBall R g) (hs : OnBall R (S.sort g)) :
    mass (S.sort g) = mass g :=
  S.sort_integral g (fun r => r ^ 2) hg.sq hs.sq

/-- The sorted pair has no larger first radial moment. A strictly
misordered pair gives a strict drop, which persists on an open set. -/
theorem sort_moment (hg : OnBall R g) (hs : OnBall R (S.sort g)) {p : Euc d}
    (hp : ‖p‖ < ‖S.σ p‖) (hgp : g p < g (S.σ p)) :
    moment (S.sort g) < moment g := by
  refine S.integral_lt_of_pair hs.weighted hg.weighted
    (continuous_norm.mul hs.cont) (continuous_norm.mul hg.cont) ?_ (x := p) ?_
  · intro x hx
    dsimp only [pairSum]
    rw [(S.sort_near g hx).1, (S.sort_near g hx).2]
    rcases le_total (g (S.σ x)) (g x) with h | h
    · rw [max_eq_left h, min_eq_right h]
    · rw [max_eq_right h, min_eq_left h]
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  · dsimp only [pairSum]
    rw [(S.sort_near g hp.le).1, (S.sort_near g hp.le).2,
      max_eq_right hgp.le, min_eq_left hgp.le]
    linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hgp)]

end Mirror

end Polar

end Rearrange
end Drum
end
