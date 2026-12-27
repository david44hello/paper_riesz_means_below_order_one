-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingTransfer

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Common counting-function integration for the A4 tests. -/

variable {Y : Set (Euc d)} {a b t σ E : ℝ}

theorem count_step (hd : 1 ≤ d) (hY : IsFiniteVolOpen Y) (p : ℝ → ℝ) (x : ℝ) :
    (∑' j : ℕ, (Ici (dirichletEig0 Y j)).indicator p x) =
      p x * (dirichletCount Y x : ℝ) := by
  let N := dirichletCount Y x
  have he (j : ℕ) : x ∈ Ici (dirichletEig0 Y j) ↔ j ∈ Finset.range N := by
    rw [Finset.mem_range]
    exact (le_dirichletCount_iff_eig_le hd hY (n := j+1) (by omega)).symm
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => Set.indicator_of_notMem (mt (he j).mp hj) _)]
  rw [Finset.sum_congr rfl (g := fun _ => p x)
    (fun j hj => Set.indicator_of_mem ((he j).mpr hj) _)]
  simp [N, mul_comm]

theorem sum_integral_nonnegative {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} (hf : ∀ j, Integrable (F j) μ)
    (hp : ∀ j x, 0 ≤ F j x) (hs : Summable (fun j => ∫ x, F j x ∂μ)) :
    Integrable (fun x => ∑' j, F j x) μ ∧
    (∫ x, ∑' j, F j x ∂μ) = ∑' j, ∫ x, F j x ∂μ := by
  have H : Summable (fun j => ∫ x, ‖F j x‖ ∂μ) := by
    simp_rw [Real.norm_eq_abs, fun i x => abs_of_nonneg (hp i x)]
    exact hs
  have h := (hasSum_integral_of_summable_integral_norm hf H).tsum_eq.symm
  refine ⟨?_, h⟩
  by_cases h0 : (∑' j, ∫ x, F j x ∂μ) = 0
  · have he (j : ℕ) : ∀ᵐ x ∂μ, F j x = 0 := by
      have hi := hs.le_tsum j (fun i _ => integral_nonneg (hp i))
      exact (integral_eq_zero_iff_of_nonneg (hp j) (hf j)).mp
        (le_antisymm (hi.trans_eq h0) (integral_nonneg (hp j)))
    refine (integrable_zero ℝ ℝ μ).congr ?_
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp [hx]
  · by_contra hn
    exact h0 (h.symm.trans (integral_undef hn))

theorem count_pair (hd : 1 ≤ d) (hY : IsFiniteVolOpen Y) {p T : ℝ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (ht : ∀ a : ℝ, 0 ≤ a → IntegrableOn p (Ioi a) ∧
      (∫ x in Ioi a, p x) = T a)
    (hs : Summable (fun j => T (dirichletEig0 Y j))) :
    Paired p (fun x => dirichletCount Y x) (∑' j, T (dirichletEig0 Y j)) := by
  let F (j : ℕ) := (Ici (dirichletEig0 Y j)).indicator p
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hi (j : ℕ) : Integrable (F j) μ := by
    have hc : IntegrableOn p (Ici (dirichletEig0 Y j)) := by
      unfold IntegrableOn
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact (ht _ (dirichletEig0_nonneg Y j)).1
    exact (hc.integrable_indicator measurableSet_Ici).integrableOn
  have he (j : ℕ) : (∫ x, F j x ∂μ) = T (dirichletEig0 Y j) := by
    unfold F μ
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ici.mpr (dirichletEig0_nonneg Y j)),
      integral_Ici_eq_integral_Ioi]
    exact (ht _ (dirichletEig0_nonneg Y j)).2
  have hss : Summable (fun j => ∫ x, F j x ∂μ) := by simpa only [he] using hs
  have h := sum_integral_nonnegative hi (fun j x => Set.indicator_nonneg (fun y _ => hp y) x) hss
  simp_rw [he, F, count_step hd hY p] at h
  exact h

theorem Paired.scale {p f : ℝ → ℝ} (h : Paired p f a) (b : ℝ) :
    Paired p (fun x => b * f x) (b*a) := by
  simp only [Paired, mul_left_comm (p _) b, integral_const_mul]
  exact ⟨h.1.const_mul _, by rw [h.2]⟩

theorem Paired.sub {p f g : ℝ → ℝ} (hf : Paired p f a) (hg : Paired p g b) :
    Paired p (fun x => f x - g x) (a - b) := by
  simp only [Paired, mul_sub]
  exact ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem kernel_moment (ha : -1 < a) (ht : 0 < t) :
    Paired (kernel t) (fun x => x ^ a) (Real.Gamma (1+a) / t ^ (1+a)) := by
  have h : 0 < 1+a := by linarith
  have he : (∫ x in Ioi 0, kernel t x * x ^ a) = Real.Gamma (1+a) / t ^ (1+a) := by
    have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi h ht
    rw [show 1+a-1 = a by ring, one_div, Real.inv_rpow ht.le] at hi
    simp only [kernel, neg_mul, mul_comm (Real.exp _), hi, div_eq_mul_inv]
    ring
  exact ⟨Integrable.of_integral_ne_zero (he ▸ (by positivity : Real.Gamma (1+a) / t ^ (1+a) ≠ 0)), he⟩

theorem laplace_count (hb : SignedBound) (hd : 1 ≤ d) (hY : IsFiniteVolOpen Y)
    (ht : 0 < t) :
    Paired (kernel t) (fun x => dirichletCount Y x) (heatTrace Y t / t) := by
  have hi (x : ℝ) (_ : 0 ≤ x) : IntegrableOn (kernel t) (Ioi x) ∧
      (∫ y in Ioi x, kernel t y) = Real.exp (-t*x)/t := by
    exact ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) x,
      by unfold kernel; rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht), neg_div_neg_eq]⟩
  have h := count_pair hd hY (fun x => (Real.exp_pos _).le) hi
    ((trace_summable hb hd hY ht).div_const t)
  rw [heatTrace, ite_eq_right (not_empty hY), ← tsum_div_const]
  exact h

theorem Paired.trans_value {p f : ℝ → ℝ} (h : Paired p f a) (he : a = b) :
    Paired p f b := he ▸ h

theorem laplace_weyl (m : ℕ) (ht : 0 < t) :
    Paired (kernel t) (fun x => weylConst 0 m * x^((m:ℝ)/2)) (1 / heatNorm m t) := by
  have h := (kernel_moment (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    -1 < (m:ℝ)/2) ht).scale (weylConst 0 m)
  refine h.trans_value ?_
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < 1+(m:ℝ)/2)
  unfold weylConst heatNorm
  rw [add_zero, Real.Gamma_one, Real.rpow_add ht, Real.rpow_one,
    Real.mul_rpow (by positivity) ht.le]
  field_simp

theorem heatNorm_succ (hd : 1 ≤ d) (ht : 0 < t) :
    heatNorm d t = heatNorm (d-1) t * (2 * Real.sqrt (Real.pi*t)) := by
  have h : (d:ℝ)/2 = ((d-1:ℕ):ℝ)/2 + 1/2 := by rw [Nat.cast_sub hd]; push_cast; ring
  unfold heatNorm
  rw [h, Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow,
    show 4 * Real.pi * t = 4 * (Real.pi*t) by ring, Real.sqrt_mul (by norm_num)]
  norm_num
  ring

theorem laplaceTests (hb : SignedBound) (hd : 1 ≤ d) : LaplaceTests d := by
  intro t ht
  have hn (m : ℕ) : 0 < heatNorm m t := by unfold heatNorm; positivity
  constructor
  · have h := (laplace_weyl (d-1) ht).scale (1/4)
    have he : profile d = fun x => (1:ℝ)/4 * (weylConst 0 (d-1) * x^(((d-1:ℕ):ℝ)/2)) := by
      funext x; unfold profile; ring
    rw [he]
    apply h.trans_value
    rw [heatNorm_succ hd ht, Heat.coeff]
    have := hn (d-1)
    field_simp
    ring
  · intro Y hY
    have h := ((laplace_weyl d ht).scale (vol Y)).sub (laplace_count hb hd hY ht)
    have he : countGap Y = fun x => vol Y * (weylConst 0 d * x^((d:ℝ)/2)) -
        dirichletCount Y x := by funext x; unfold countGap; ring
    rw [he]
    apply h.trans_value
    unfold heatNorm traceLoss
    field_simp

end Moving
end Drum
end
