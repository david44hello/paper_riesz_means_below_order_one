-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.FreeEnds

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Pointwise Convolution
noncomputable section
namespace Drum
open Classical Real

set_option autoImplicit false

/-!
## Smooth approximation of a finite family of Dirichlet trials

We work with the mass and energy separately, so no division by the mass is
needed. We use the usual sup norm on finite coefficient vectors. Its unit
sphere is compact, and each coordinate on the sphere has norm at most one.
This also covers the empty family, whose coefficient sphere is empty.
-/

namespace CoreDensity

variable {d n : ℕ} {U : Set (Euc d)}

def blend (f : Fin n → Euc d → ℝ) (a : Fin n → ℝ) : Euc d → ℝ :=
  ∑ i, a i • f i

theorem blend_mem {f : Fin n → Euc d → ℝ} (hf : ∀ i, f i ∈ testFunctions U)
    (a : Fin n → ℝ) : blend f a ∈ testFunctions U :=
  (testFunctions U).sum_mem fun i _ => (testFunctions U).smul_mem _ (hf i)

theorem blend_smul (f : Fin n → Euc d → ℝ) (a : Fin n → ℝ) (r : ℝ) :
    blend f (r • a) = r • blend f a := by
  simp only [blend, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]

theorem mass_scale (v : Euc d → ℝ) (r : ℝ) : mass (r • v) = r ^ 2 * mass v := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

theorem energy_scale {v : Euc d → ℝ} (hv : ContDiff ℝ 1 v) (r : ℝ) :
    energy (r • v) = r ^ 2 * energy v := by
  have he (x : Euc d) : gradSq (r • v) x = r ^ 2 * gradSq v x := by
    rw [gradSq, gradSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd, pd, fderiv_const_smul ((hv.differentiable one_ne_zero) x)]
    simp [mul_pow]
  simp only [energy, he, integral_const_mul]

theorem unit_to_all {f : Fin n → Euc d → ℝ} {r : ℝ}
    (hf : ∀ i, f i ∈ testFunctions U)
    (h : ∀ a ∈ Metric.sphere (0 : Fin n → ℝ) 1, energy (blend f a) < r * mass (blend f a))
    (a : Fin n → ℝ) (ha : a ≠ 0) :
    energy (blend f a) < r * mass (blend f a) := by
  have hp := norm_pos_iff.mpr ha
  have hu : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have he := h _ hu
  have hd : ContDiff ℝ 1 (blend f a) := (blend_mem hf a).1.of_le (by simp)
  rw [blend_smul, energy_scale hd, mass_scale, mul_left_comm r] at he
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (‖a‖⁻¹) ^ 2)).mp he

/-- A loss of every strict margin along smooth approximants would give
a unit vector violating the original strict inequality. -/
theorem margin {w : Fin n → Euc d → ℝ}
    (hw : ∀ a : Fin n → ℝ, a ≠ 0 → energy (blend w a) < mass (blend w a))
    (f : ℕ → Fin n → Euc d → ℝ) (hf : ∀ k i, f k i ∈ testFunctions U)
    (hlim : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℕ → Fin n → ℝ) (b : Fin n → ℝ),
      (∀ k, a k ∈ Metric.sphere (0 : Fin n → ℝ) 1) → Tendsto a atTop (𝓝 b) →
      Tendsto (fun k => mass (blend (f (φ k)) (a k))) atTop (𝓝 (mass (blend w b))) ∧
      Tendsto (fun k => energy (blend (f (φ k)) (a k))) atTop (𝓝 (energy (blend w b)))) :
    ∃ (v : Fin n → Euc d → ℝ) (r : ℝ), (∀ i, v i ∈ testFunctions U) ∧ r < 1 ∧
      ∀ a : Fin n → ℝ, a ≠ 0 → energy (blend v a) < r * mass (blend v a) := by
  let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : r k < 1 := sub_lt_self _ (by positivity)
  have hrt : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  suffices ∃ k, ∀ a ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      energy (blend (f k) a) < r k * mass (blend (f k) a) by
    obtain ⟨k, hk⟩ := this
    exact ⟨f k, r k, hf k, hr k, unit_to_all (hf k) hk⟩
  by_contra! h
  choose a ha hbad using h
  obtain ⟨b, hb, φ, hφ, ht⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq ha
  have hb0 : b ≠ 0 := by
    intro he
    simp [he] at hb
  obtain ⟨hm, he⟩ := hlim φ hφ (a ∘ φ) b (fun k => ha _) ht
  have hle := le_of_tendsto_of_tendsto' ((hrt.comp hφ.tendsto_atTop).mul hm) he
    (fun k => hbad (φ k))
  rw [one_mul] at hle
  exact (hw b hb0).not_ge hle

/-! Compactly supported C¹ approximation by normalized smooth bumps. -/

def smooth (b : ContDiffBump (0 : Euc d)) (w : Euc d → ℝ) :=
  convolution (b.normed volume) w (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem smooth_derivative (b : ContDiffBump (0 : Euc d)) {w : Euc d → ℝ}
    (hw : ContDiff ℝ 1 w) (hk : HasCompactSupport w) (x : Euc d) :
    fderiv ℝ (smooth b w) x =
      convolution (b.normed volume) (fderiv ℝ w) (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  have hi : LocallyIntegrable (b.normed volume) volume := b.continuous_normed.locallyIntegrable
  have h := (hk.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hi hw x).fderiv
  have he : ContinuousLinearMap.precompR (Euc d)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = ContinuousLinearMap.lsmul ℝ ℝ := by
    ext a L
    rfl
  rw [he] at h
  exact h

theorem smooth_mem (b : ContDiffBump (0 : Euc d)) {w : Euc d → ℝ}
    (hw : ContDiff ℝ 1 w) (hk : HasCompactSupport w)
    {δ : ℝ} (hr : b.rOut ≤ δ) (hu : Metric.cthickening δ (tsupport w) ⊆ U) :
    smooth b w ∈ testFunctions U := by
  have hb : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
  refine ⟨hb.contDiff_convolution_left _ b.contDiff_normed hw.continuous.locallyIntegrable,
    hb.convolution _ hk, ?_⟩
  apply Subset.trans _ hu
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  have h : x ∈ Function.support (b.normed volume) + Function.support w :=
    support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hx
  rw [b.support_normed_eq] at h
  obtain ⟨y, hy, z, hz, rfl⟩ := h
  apply Metric.mem_cthickening_of_dist_le _ z _ _ (subset_tsupport w hz)
  rw [dist_eq_norm, add_sub_cancel_right]
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact hy.le.trans hr

/-- Both the function and its derivative are uniformly continuous on the
whole space. Choose the same bump radius for their two error bounds. -/
theorem approximate (hU : IsOpen U) {w : Euc d → ℝ}
    (hw : ContDiff ℝ 1 w) (hk : HasCompactSupport w) (hu : tsupport w ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ testFunctions U, (∀ x, dist (f x) (w x) ≤ ε) ∧
      ∀ x, dist (fderiv ℝ f x) (fderiv ℝ w x) ≤ ε := by
  obtain ⟨δ, hδ, hs⟩ := IsCompact.exists_cthickening_subset_open hk hU hu
  obtain ⟨r, hr, h₁⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hw.continuous) ε hε
  have hd := hw.continuous_fderiv one_ne_zero
  obtain ⟨s, hsp, h₂⟩ := Metric.uniformContinuous_iff.mp
    ((hk.fderiv ℝ).uniformContinuous_of_continuous hd) ε hε
  let ρ := min δ (min r s)
  have hρ : 0 < ρ := lt_min hδ (lt_min hr hsp)
  let b : ContDiffBump (0 : Euc d) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  refine ⟨smooth b w, smooth_mem b hw hk (min_le_left _ _) hs, ?_, ?_⟩
  · intro x
    apply ContDiffBump.dist_normed_convolution_le hw.continuous.aestronglyMeasurable
    intro y hy
    have h : dist y x < ρ := Metric.mem_ball.mp hy
    exact (h₁ (lt_min_iff.mp (lt_min_iff.mp h).2).1).le
  intro x
  rw [smooth_derivative b hw hk]
  apply ContDiffBump.dist_normed_convolution_le hd.aestronglyMeasurable
  intro y hy
  have h : dist y x < ρ := Metric.mem_ball.mp hy
  exact (h₂ (lt_min_iff.mp (lt_min_iff.mp h).2).2).le

/-! Stability of the two quadratic forms with varying coefficients. -/

def step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

theorem step_le (k : ℕ) : step k ≤ 1 := by
  rw [step, div_le_iff₀ (by positivity)]
  simp

theorem step_limit : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem blend_apply (f : Fin n → Euc d → ℝ) (a : Fin n → ℝ) (x : Euc d) :
    blend f a x = ∑ i, a i * f i x := by
  simp only [blend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Convergence for varying unit coefficients. The indicator of U times
a constant dominates every squared linear combination. We use this again
for each component of the gradient. -/
theorem mass_limit (hU : IsFiniteVolOpen U)
    {w : Fin n → Euc d → ℝ} {f : ℕ → Fin n → Euc d → ℝ}
    (hw : ∀ i, Continuous (w i) ∧ HasCompactSupport (w i))
    (hf : ∀ k i, Continuous (f k i) ∧ ∀ x ∉ U, f k i x = 0)
    (herr : ∀ k i x, dist (f k i x) (w i x) ≤ step k)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {a : ℕ → Fin n → ℝ} {b : Fin n → ℝ}
    (ha : ∀ k, a k ∈ Metric.sphere (0 : Fin n → ℝ) 1) (ht : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k => mass (blend (f (φ k)) (a k))) atTop (𝓝 (mass (blend w b))) := by
  choose C hC using fun i => (hw i).2.exists_bound_of_continuous (hw i).1
  let M := ∑ i, (1 + C i)
  have hbound (k : ℕ) (x : Euc d) : ‖blend (f (φ k)) (a k) x‖ ≤ M := by
    rw [blend_apply]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    have hn : ‖a k‖ = 1 := by simpa [Metric.mem_sphere] using ha k
    have hi := (norm_le_pi_norm (a k) i).trans_eq hn
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hi).trans
    have h := (herr (φ k) i x).trans (step_le _)
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h (hC i x))
  unfold mass
  refine tendsto_integral_of_dominated_convergence (U.indicator (fun _ => M ^ 2))
    (fun k => ?_) ((integrable_indicator_iff hU.1.measurableSet).mpr
      (integrableOn_const hU.2.2.ne)) (fun k => ?_) ?_
  · apply Continuous.aestronglyMeasurable
    simp only [blend_apply]
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hf _ i).1).pow 2
  · filter_upwards with x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hbound k x) 2
      simpa only [Real.norm_eq_abs, sq_abs] using h
    rw [indicator_of_notMem hx, blend_apply]
    simp [fun i => (hf (φ k) i).2 x hx]
  filter_upwards with x
  simp only [blend_apply]
  apply Filter.Tendsto.pow
  refine tendsto_finsetSum _ fun i _ => ?_
  refine ((continuous_apply i).tendsto b |>.comp ht).mul ?_
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => herr _ i x)
      (step_limit.comp hφ.tendsto_atTop))

theorem pd_cont {v : Euc d → ℝ} (hv : ContDiff ℝ 1 v) (j : Fin d) :
    Continuous (pd j v) :=
  (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pd_compact {v : Euc d → ℝ} (hv : HasCompactSupport v) (j : Fin d) :
    HasCompactSupport (pd j v) := hv.fderiv_apply ℝ (EuclideanSpace.single j 1)

theorem pd_dist (u v : Euc d → ℝ) (j : Fin d) (x : Euc d) :
    dist (pd j u x) (pd j v x) ≤ dist (fderiv ℝ u x) (fderiv ℝ v x) := by
  rw [dist_eq_norm, dist_eq_norm]
  simpa [pd] using (fderiv ℝ u x - fderiv ℝ v x).le_opNorm (EuclideanSpace.single j 1)

theorem energy_split {v : Euc d → ℝ} (hd : ContDiff ℝ 1 v) (hk : HasCompactSupport v) :
    energy v = ∑ j, mass (pd j v) := by
  unfold energy gradSq mass
  apply integral_finsetSum
  intro j _
  have hc : Continuous (fun x => pd j v x ^ 2) := (pd_cont hd j).pow 2
  exact hc.integrable_of_hasCompactSupport
    ((pd_compact hk j).comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))

theorem energy_blend {w : Fin n → Euc d → ℝ}
    (hw : ∀ i, ContDiff ℝ 1 (w i) ∧ HasCompactSupport (w i)) (a : Fin n → ℝ) :
    energy (blend w a) = ∑ j, mass (blend (fun i => pd j (w i)) a) := by
  have hs (s : Finset (Fin n)) :
      ContDiff ℝ 1 (∑ i ∈ s, a i • w i) ∧ HasCompactSupport (∑ i ∈ s, a i • w i) ∧
      ∀ j, pd j (∑ i ∈ s, a i • w i) = ∑ i ∈ s, a i • pd j (w i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨contDiff_const, HasCompactSupport.zero, fun j => by ext; simp [pd]⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hdi : ContDiff ℝ 1 (a i • w i) := contDiff_const.smul (hw i).1
      have hki : HasCompactSupport (a i • w i) :=
        (hw i).2.smul_left (f := fun _ => a i)
      refine ⟨hdi.add ih.1, hki.add ih.2.1, fun j => ?_⟩
      rw [Finset.sum_insert hi, ← ih.2.2 j]
      funext x
      rw [pd, fderiv_add (hdi.differentiable one_ne_zero x)
        (ih.1.differentiable one_ne_zero x),
        fderiv_const_smul ((hw i).1.differentiable one_ne_zero x)]
      rfl
  obtain ⟨hd, hk, hp⟩ := hs Finset.univ
  unfold blend
  rw [energy_split hd hk]
  exact Finset.sum_congr rfl fun j _ => congrArg mass (hp j)

theorem energy_limit (hU : IsFiniteVolOpen U)
    {w : Fin n → Euc d → ℝ} {f : ℕ → Fin n → Euc d → ℝ}
    (hw : ∀ i, ContDiff ℝ 1 (w i) ∧ HasCompactSupport (w i))
    (hf : ∀ k i, f k i ∈ testFunctions U)
    (herr : ∀ k i x, dist (fderiv ℝ (f k i) x) (fderiv ℝ (w i) x) ≤ step k)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {a : ℕ → Fin n → ℝ} {b : Fin n → ℝ}
    (ha : ∀ k, a k ∈ Metric.sphere (0 : Fin n → ℝ) 1) (ht : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k => energy (blend (f (φ k)) (a k))) atTop (𝓝 (energy (blend w b))) := by
  have hc (k i) : ContDiff ℝ 1 (f k i) := (hf k i).1.of_le (by simp)
  have hd (k : ℕ) := energy_blend (w := f k)
    (fun i => ⟨hc k i, (hf k i).2.1⟩)
  simp only [hd, energy_blend hw]
  refine tendsto_finsetSum _ fun j _ => ?_
  apply mass_limit (f := fun k i => pd j (f k i)) (w := fun i => pd j (w i)) hU
    (fun i => ⟨pd_cont (hw i).1 j, pd_compact (hw i).2 j⟩) _
    (fun k i x => (pd_dist _ _ j x).trans (herr k i x)) hφ ha ht
  intro k i
  refine ⟨pd_cont (hc k i) j, fun x hx => ?_⟩
  have h : x ∉ tsupport (f k i) := fun h => hx ((hf k i).2.2 h)
  rw [pd, fderiv_of_notMem_tsupport ℝ h]
  rfl

end CoreDensity

open CoreDensity in
/-- Smooth compact trial families preserve the strict Rayleigh inequality
with a single margin for all nonzero coefficient vectors. -/
theorem countCoreDensity_proof : CountCoreDensity := by
  intro d n U hU w hw hneg
  choose f hf hv hd using fun k i =>
    approximate hU.1 (hw i).1 (hw i).2.1 (hw i).2.2 (step_pos k)
  refine margin (w := w) hneg f hf ?_
  intro φ hφ a b ha ht
  refine ⟨mass_limit (w := w) (f := f) hU
    (fun i => ⟨(hw i).1.continuous, (hw i).2.1⟩) ?_ hv hφ ha ht,
    energy_limit (w := w) (f := f) hU
      (fun i => ⟨(hw i).1, (hw i).2.1⟩) hf hd hφ ha ht⟩
  intro k i
  exact ⟨(hf k i).1.continuous, fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((hf k i).2.2 h)⟩

end Drum
