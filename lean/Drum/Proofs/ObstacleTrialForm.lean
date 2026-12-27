-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialLimits

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {t : ℝ}

variable {v y : ℕ → Euc d → ℝ} {f g w b : Euc d → ℝ} {a : ℝ}

/-- Conditions on a common smooth multiplier. The last condition enforces
zero Dirichlet data even when the obstacle has zero volume. -/
structure Cut (S U : Set (Euc d)) (w b : Euc d → ℝ) : Prop where
  smooth : ContDiff ℝ (∞ : WithTop ℕ∞) w
  bound : ∀ x, |w x| ≤ 1
  major : Mult b
  slope : ∀ x, gradSq w x ≤ b x
  vanish : ∀ x ∈ S, x ∉ U → w =ᶠ[𝓝 x] 0

theorem Cut.mult (h : Cut S U w b) : Mult w := ⟨h.smooth.continuous, 1, h.bound⟩

theorem Cut.testS (h : Cut S U w b) (hf : f ∈ testFunctions S) : w * f ∈ testFunctions S :=
  ⟨h.smooth.mul hf.1, hf.2.1.mul_left, fun _ hx => hf.2.2 (tsupport_mul_subset_right hx)⟩

theorem Cut.testU (h : Cut S U w b) (hf : f ∈ testFunctions S) : w * f ∈ testFunctions U := by
  have hs := h.testS hf
  refine ⟨hs.1, hs.2.1, fun x hx => ?_⟩
  by_contra hn
  refine (show x ∉ tsupport (w * f) from ?_) hx
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [h.vanish x (hs.2.2 hx) hn] with z hz
  change w z = 0 at hz
  simp [hz]

theorem grad_int (hf : f ∈ testFunctions S) : Integrable (gradSq f) := by
  unfold gradSq
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i f) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hf.1.continuous_fderiv (by simp))
  exact sqInt (hc.memLp_of_hasCompactSupport (hf.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)))

def pert (a : ℝ) (w f : Euc d → ℝ) := f - a • (w * (w * f))

theorem Cut.pert_test (h : Cut S U w b) (hf : f ∈ testFunctions S) (a : ℝ) :
    pert a w f ∈ testFunctions S :=
  (testFunctions S).sub_mem hf ((testFunctions S).smul_mem a (h.testS (h.testS hf)))

private theorem pd_mul (hw : Differentiable ℝ w) (hf : Differentiable ℝ f)
    (x : Euc d) (i : Fin d) :
    pd i (w * f) x = w x * pd i f x + f x * pd i w x := by
  unfold pd
  rw [((hw x).hasFDerivAt.mul (hf x).hasFDerivAt).fderiv]
  rfl

private theorem pert_sq (c p q a : ℝ) (hc : |c| ≤ 1) :
    (p - a * (c * (c * p + q) + c * q)) ^ 2 + 2 * a * (1 - a) * (c * p + q) ^ 2 ≤
      p ^ 2 + 2 * a * (1 + a) * q ^ 2 := by
  have hc' : c ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h : (c * (c * p + q) + c * q) ^ 2 ≤ 2 * ((c * p + q) ^ 2 + q ^ 2) := by
    rw [← mul_add, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hc').trans
      (by nlinarith only [sq_nonneg (c * p + q - q)])
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

/-- The second-order remainder is bounded using only the contraction
property. In particular, no pointwise information on a mode's gradient
is needed. -/
theorem Cut.grad (h : Cut S U w b) (hf : f ∈ testFunctions S) (a : ℝ) (ha : 0 ≤ a)
    (x : Euc d) :
    gradSq (pert a w f) x + 2 * a * (1 - a) * gradSq (w * f) x ≤
      gradSq f x + 2 * a * (1 + a) * (b x * f x ^ 2) := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.slope x) (sq_nonneg (f x))) (by positivity)))
  have hw := h.smooth.differentiable (by simp)
  have hf' := hf.1.differentiable (by simp)
  have hd := hw.mul hf'
  have hd' := hw.mul hd
  unfold gradSq
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpd : pd i (pert a w f) x = pd i f x - a * pd i (w * (w * f)) x := by
    unfold pd pert
    rw [((hf' x).hasFDerivAt.sub ((hd' x).hasFDerivAt.const_smul a)).fderiv]
    rfl
  rw [hpd, pd_mul hw hd, pd_mul hw hf', Pi.mul_apply, mul_assoc (w x) (f x),
    mul_comm (pd i w x ^ 2), ← mul_pow]
  exact pert_sq _ _ _ _ (h.bound x)

theorem Cut.form (h : Cut S U w b) (hf : f ∈ testFunctions S) (a : ℝ) (ha : 0 ≤ a) :
    energy (pert a w f) + 2 * a * (1 - a) * energy (w * f) ≤
      energy f + 2 * a * (1 + a) * quad b f := by
  have hi := grad_int (h.pert_test hf a)
  have hj := (grad_int (h.testS hf)).const_mul (2 * a * (1 - a))
  have hk := (h.major.int (memTest hf)).const_mul (2 * a * (1 + a))
  unfold energy quad
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj,
    ← integral_add (grad_int hf) hk]
  exact integral_mono (hi.add hj) ((grad_int hf).add hk) (h.grad hf a ha)

private theorem inner_pert (h : Cut S U w b) (hg : MemLp g 2)
    (hf : MemLp f 2) (a : ℝ) :
    l2Inner g (pert a w f) = l2Inner g f - a * l2Inner (w * g) (w * f) := by
  have hi : Integrable (fun x => g x * f x) := hg.integrable_mul hf
  have hj : Integrable (fun x => (w * g) x * (w * f) x) :=
    (h.mult.lp hg).integrable_mul (h.mult.lp hf)
  unfold l2Inner
  rw [← integral_const_mul, ← integral_sub hi (hj.const_mul a)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [pert, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring

/-- Apply the spectral estimate on each of the two smooth cores. -/
theorem Cut.compare (h : Cut S U w b) (hs : Modes S v) (hu : Trace U t y)
    (j : ℕ) (hf : f ∈ testFunctions S) (ha : 0 < a) (ha' : a ≤ 1) :
    dirichletEig0 S j * (2 * (l2Inner (v j) f - a * l2Inner (w * v j) (w * f)) - 1)
      + 2 * a * (1 - a) * (t * mass (w * f) - positive U t y (w * f)) ≤
    energy f + 2 * a * (1 + a) * quad b f := by
  rw [← inner_pert h (hs.lp j) (memTest hf)]
  exact (add_le_add (hs.tangent j (h.pert_test hf a))
    (mul_le_mul_of_nonneg_left (sub_le_comm.mp (hu.bound _ (h.testU hf)))
      (mul_nonneg (by positivity) (sub_nonneg.mpr ha')))).trans (h.form hf a ha.le)

/-- The first variation inequality for a Dirichlet mode is derived
from core Parseval and mode recovery. The L² limit uses only bounded
multipliers. -/
theorem Cut.variation (h : Cut S U w b) (hs : Modes S v) (hu : Trace U t y)
    (j : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    (1 - a) * (t * mass (w * v j) - positive U t y (w * v j)) ≤
      dirichletEig0 S j * mass (w * v j) + (1 + a) * quad b (v j) := by
  obtain ⟨F, hF, hm, he⟩ := hs.core j
  have hlim : Converges F (v j) := ⟨fun n => memTest (hF n), hs.lp j, hm⟩
  have hw := hlim.mul h.mult
  have hi := (Converges.fixed (hs.lp j)).ip hlim
  rw [hs.orth, ite_eq_left rfl] at hi
  have hj := (Converges.fixed hw.lim).ip hw
  rw [show l2Inner (w * v j) (w * v j) = mass (w * v j) by simp only [l2Inner, mass, sq]] at hj
  have hl := ((((hi.sub (hj.const_mul a)).const_mul 2).sub_const 1).const_mul
    (dirichletEig0 S j)).add
    (((hw.norm.const_mul t).sub (hu.tendsto hw)).const_mul (2 * a * (1 - a)))
  have hr := he.add ((hlim.weight h.major).const_mul (2 * a * (1 + a)))
  have hle := le_of_tendsto_of_tendsto' hl hr fun n => h.compare hs hu j (hF n) ha ha'
  apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
  linarith only [hle]

theorem Cut.mode (h : Cut S U w b) (hs : Modes S v) (hu : Trace U t y) (j : ℕ) :
    (t - dirichletEig0 S j) * mass (w * v j) - quad b (v j) ≤ positive U t y (w * v j) := by
  have ha : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (ha.const_sub 1).mul_const (t * mass (w * v j) - positive U t y (w * v j))
  have hr := ((ha.const_add 1).mul_const (quad b (v j))).const_add
    (dirichletEig0 S j * mass (w * v j))
  have hle := le_of_tendsto_of_tendsto' hl hr fun n =>
    h.variation hs hu j (by positivity) (by rw [div_le_iff₀ (by positivity), one_mul]; simp)
  linarith only [hle]

end ObstacleTrial
end Drum
end
