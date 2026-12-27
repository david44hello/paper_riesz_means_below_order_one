-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Crossing
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Speed
open Matrix Complex
open scoped Matrix.Norms.Operator
open Phase
variable {m : ℕ}


/-- Jacobi's formula for a real parameter and complex matrix entries. -/
theorem det_rate {A : ℝ → CMat m} {B : CMat m} {t : ℝ}
    (hd : HasDerivAt A B t) (h : IsUnit (A t)) :
    HasDerivAt (fun s => (A s).det) ((A t).det * (B * (A t)⁻¹).trace) t := by
  rw [Matrix.trace_mul_comm]
  exact ((Matrix.hasFDerivAt_det ((isUnit_iff_isUnit_det _).mp h)).restrictScalars ℝ).comp_hasDerivAt t hd

/-- Any continuous real lift has local logarithmic derivative. -/
theorem lift_rate {φ : ℝ → ℝ} {f : ℝ → ℂ} {t : ℝ} {u : ℂ}
    (hc : ContinuousAt φ t) (he : ∀ᶠ s in 𝓝 t,
      Complex.exp ((2 * φ s : ℝ) * Complex.I) = f s)
    (hd : HasDerivAt f (f t * u) t) : HasDerivAt φ (u.im / 2) t := by
  have hf : f t ≠ 0 := he.self_of_nhds ▸ Complex.exp_ne_zero _
  have hn : f t / f t = 1 := div_self hf
  have hg := (hd.div_const (f t)).clog_real (by
    change f t / f t ∈ slitPlane
    rw [hn]
    exact Complex.one_mem_slitPlane)
  have hdlog : HasDerivAt (fun s => Complex.log (f s / f t)) u t := by
    refine hg.congr_deriv ?_
    rw [hn, div_one]
    field_simp
  have hi : HasDerivAt (fun s => (Complex.log (f s / f t)).im) u.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hdlog
  have hx : ∀ᶠ s in 𝓝 t, 2 * φ s - 2 * φ t ∈ Ioo (-Real.pi) Real.pi :=
    ((hc.const_mul (2:ℝ)).sub_const (2 * φ t)).eventually
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  apply ((hi.div_const 2).add_const (φ t)).congr_of_eventuallyEq
  filter_upwards [he, hx] with s hs h
  rw [← hs, ← he.self_of_nhds, ← Complex.exp_sub, ← sub_mul]
  have hl : ((↑(2 * φ s : ℝ) - ↑(2 * φ t : ℝ)) * Complex.I).im = 2 * φ s - 2 * φ t := by simp
  rw [Complex.log_exp (hl.symm ▸ h.1) (hl.symm ▸ h.2.le),hl]
  ring

end Speed

end Drum
end
