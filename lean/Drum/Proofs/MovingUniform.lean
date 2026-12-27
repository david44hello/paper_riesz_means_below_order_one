-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingGaussian

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Uniform continuity of the Gaussian averages independently of the domain.
Use L¹ translation continuity via dominated convergence of the minimum. -/

def density (x : Euc d) := Real.exp (-(‖x‖^2)/(2*(1:ℝ)^2))

theorem density_continuous : Continuous (density (d := d)) := by unfold density; fun_prop

theorem density_pos (x : Euc d) : 0 < density x := Real.exp_pos _

theorem l1_translate (g : Euc d → ℝ) (hg : Integrable g) (hc : Continuous g) (hp : ∀ x, 0 ≤ g x) :
    Tendsto (fun h => ∫ x, |g x - g (h+x)|) (𝓝 0) (𝓝 0) := by
  let m (h x : Euc d) := min (g x) (g (h+x))
  have hm (h : Euc d) : Continuous (m h) := by unfold m; fun_prop
  have hb (h x : Euc d) : ‖m h x‖ ≤ g x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp x) (hp (h+x)))]
    exact min_le_left _ _
  have H : Continuous (fun h => ∫ x, m h x) :=
    continuous_of_dominated (fun h => (hm h).aestronglyMeasurable)
      (fun h => Eventually.of_forall (hb h)) hg
      (Eventually.of_forall fun x => by unfold m; fun_prop)
  have he (h : Euc d) : (∫ x, |g x - g (h+x)|) =
      (∫ x, g x) + (∫ x, g x) - 2 * (∫ x, m h x) := by
    have hi := hg.mono' (hm h).aestronglyMeasurable (Eventually.of_forall (hb h))
    have h0 (x : Euc d) : |g x - g (h+x)| = g x + g (h+x) - 2 * m h x := by
      unfold m; grind
    simp_rw [h0]
    rw [integral_sub (f := fun x => g x + g (h+x)) (hg.add (hg.comp_add_left h))
      (hi.const_mul 2), integral_const_mul,
      integral_add hg (hg.comp_add_left h), integral_add_left_eq_self]
  simp_rw [he]
  have h := (tendsto_const_nhds (x := (∫ x, g x) + (∫ x, g x))).sub
    ((H.tendsto (0:Euc d)).const_mul 2)
  have h0 : m 0 = g := by ext; simp [m]
  rw [h0, show (∫ x, g x) + (∫ x, g x) - 2 * (∫ x, g x) = 0 by ring] at h
  exact h

theorem density_integrable : Integrable (density (d := d)) := by
  have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1:ℂ)/2) (by norm_num) 0 (0:Euc d)).norm
  refine hi.congr (Eventually.of_forall ?_)
  intro x
  simp only [density, zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

theorem gaussian_uniform (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (U : Set (Euc d)) (x y : Euc d), dist y x < r →
      |gaussianAverage U 1 x - gaussianAverage U 1 y| < ε := by
  let C := (Real.sqrt (2 * Real.pi) * 1)^d
  have hc : 0 < C := by unfold C; positivity
  have hg := density_integrable (d := d)
  have ht := l1_translate density hg density_continuous (fun x => (density_pos x).le)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (mul_pos hε hc)))
  refine ⟨r,hr,?_⟩
  intro U x y hxy
  have hx := (hg.comp_sub_left x).integrableOn (s := U)
  have hy := (hg.comp_sub_left y).integrableOn (s := U)
  change |(∫ z in U, density (x-z))/C - (∫ z in U, density (y-z))/C| < ε
  rw [← sub_div, abs_div, abs_of_pos hc, div_lt_iff₀ hc, ← integral_sub hx hy]
  have hi := ((hg.comp_sub_left x).sub (hg.comp_sub_left y)).abs
  refine abs_integral_le_integral_abs.trans_lt
    ((setIntegral_le_integral (f := fun z => |density (x-z) - density (y-z)|)
      hi (Eventually.of_forall fun _ => abs_nonneg _)).trans_lt ?_)
  have h0 := h (show dist (y-x) 0 < r by simpa [dist_eq_norm] using hxy)
  rw [← integral_sub_left_eq_self (fun z => |density z - density (y-x+z)|) volume x] at h0
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using h0

end Moving
end Drum
end
