-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.HeatFacts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier
namespace HeatSaturation
open UpperTrial Projection

variable {d : ℕ} {S : Set (Euc d)} {K : Family d} {t : ℝ}

/-! The row identity and the integrable diagonal at twice the time give
a bound on the heat operator in real L². This lets us pass the tangent
inequality from the test functions to the form domain. -/

theorem action_congr {f g : Euc d → ℝ} (h : f =ᵐ[volume] g) :
    applyHeat K t f = applyHeat K t g := by
  funext x
  unfold applyHeat l2Inner
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

theorem action_meas (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) :
    Measurable (applyHeat K t F) := by
  have hm : Measurable (fun p : Euc d × Euc d => F p.2 * K t p.1 p.2) :=
    ((Lp.stronglyMeasurable F).measurable.comp measurable_snd).mul (hk.meas t ht)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem action_row (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) (x : Euc d) :
    applyHeat K t F x = ⟪F, ((hk.rows t ht x).1.1.toLp (K t x))⟫ := by
  rw [L2.inner_def, applyHeat, l2Inner]
  apply integral_congr_ae
  filter_upwards [(hk.rows t ht x).1.1.coeFn_toLp] with y hy
  rw [Real.inner_apply, hy]

theorem action_sq (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) (x : Euc d) :
    (applyHeat K t F x) ^ 2 ≤ ‖F‖ ^ 2 * K (2*t) x x := by
  obtain ⟨hr, he⟩ := hk.rows t ht x
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℝ) F (hr.1.toLp (K t x))) 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, realNormLp, he] at h
  rwa [action_row hk ht F x]

theorem action_lp (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) :
    MemLp (applyHeat K t F) 2 := by
  have hm := action_meas hk ht F
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine ((hk.finite (2*t) (by positivity)).const_mul (‖F‖ ^ 2)).mono'
    (hm.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  exact action_sq hk ht F x

def act (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) : RealSpace d :=
  (action_lp hk ht F).toLp _

theorem act_ae (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) :
    (act hk ht F : Euc d → ℝ) =ᵐ[volume] applyHeat K t F :=
  (action_lp hk ht F).coeFn_toLp

theorem act_sub (hk : KernelFacts S K) (ht : 0 < t) (F G : RealSpace d) :
    act hk ht (F-G) = act hk ht F - act hk ht G := by
  apply Lp.ext
  filter_upwards [act_ae hk ht (F-G), Lp.coeFn_sub (act hk ht F) (act hk ht G),
    act_ae hk ht F, act_ae hk ht G] with x h h' hf hg
  rw [h, h', Pi.sub_apply, hf, hg, action_row hk ht (F-G) x,
    action_row hk ht F x, action_row hk ht G x, inner_sub_left]

theorem act_bound (hk : KernelFacts S K) (ht : 0 < t) (F : RealSpace d) :
    ‖act hk ht F‖ ^ 2 ≤ ‖F‖ ^ 2 * ∫ x, K (2*t) x x := by
  rw [act, realNormLp, mass, ← integral_const_mul]
  refine integral_mono ?_ ((hk.finite (2*t) (by positivity)).const_mul _) (action_sq hk ht F)
  simp only [sq]
  exact (action_lp hk ht F).integrable_mul (action_lp hk ht F)

theorem act_tendsto (hk : KernelFacts S K) (ht : 0 < t)
    {u : ℕ → RealSpace d} {F : RealSpace d} (hu : Tendsto u atTop (𝓝 F)) :
    Tendsto (fun n => act hk ht (u n)) atTop (𝓝 (act hk ht F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2
  have hb (n : ℕ) : ‖act hk ht (u n) - act hk ht F‖ ≤
      Real.sqrt (‖u n - F‖ ^ 2 * ∫ x, K (2*t) x x) := by
    rw [← act_sub]
    exact Real.le_sqrt_of_sq_le (act_bound hk ht _)
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (hn.mul_const (∫ x, K (2*t) x x)).sqrt

theorem act_inner (hk : KernelFacts S K) (ht : 0 < t)
    {F : RealSpace d} {f : Euc d → ℝ} (he : (F : Euc d → ℝ) =ᵐ[volume] f) :
    ⟪F, act hk ht F⟫ = l2Inner f (applyHeat K t f) := by
  rw [L2.inner_def, l2Inner, ← action_congr he]
  apply integral_congr_ae
  filter_upwards [he, act_ae hk ht F] with x hx ha
  rw [Real.inner_apply, hx, ha]

/-- Pass to the simultaneous form and L² limit in the core inequality. -/
theorem tangent_form (hk : KernelFacts S K) (htan : HeatTangent S K) (ht : 0 < t)
    {z : H d} {f : Euc d → ℝ} (hf : Represents S z f) (r : ℝ) :
    Real.exp (-t*r) * ((1 + t*r) * ‖Projection.low z‖ ^ 2 -
      t * (‖z‖ ^ 2 - ‖Projection.low z‖ ^ 2)) ≤ l2Inner f (applyHeat K t f) := by
  obtain ⟨u,F,he,hu,hF⟩ := hf
  have hmass : Tendsto (fun n => mass (u n).val) atTop (𝓝 (‖Projection.low z‖ ^ 2)) := by
    simp_rw [← liftMass]
    exact ((lowCont.tendsto _).comp hu).norm.pow 2
  have henergy : Tendsto (fun n => energy (u n).val) atTop
      (𝓝 (‖z‖ ^ 2 - ‖Projection.low z‖ ^ 2)) := by
    simpa only [liftNorm, add_sub_cancel_left] using (hu.norm.pow 2).sub hmass
  rw [← act_inner hk ht he]
  refine le_of_tendsto_of_tendsto'
    (((hmass.const_mul (1 + t*r)).sub (henergy.const_mul t)).const_mul (Real.exp (-t*r)))
    (hF.inner (act_tendsto hk ht hF)) fun n => ?_
  rw [act_inner hk ht (physicalAE (u n))]
  exact htan t ht r _ (u n).property

variable {b : ℕ → H d} {v : ℕ → Euc d → ℝ}

theorem tangent_mode (hk : KernelFacts S K) (htan : HeatTangent S K)
    (hm : RealModes S b v) (ht : 0 < t) (i : ℕ) :
    Real.exp (-t * dirichletEig0 S i) ≤ l2Inner (v i) (applyHeat K t (v i)) := by
  have h := tangent_form hk htan ht (hm.rep i) (dirichletEig0 S i)
  rw [hm.unit i, normMode hm.toModes i, mul_one, add_sub_cancel_left,
    add_sub_cancel_right, mul_one] at h
  exact h

theorem vector_ae (hm : RealModes S b v) (i : ℕ) :
    (hm.vector i : Euc d → ℝ) =ᵐ[volume] v i :=
  (hm.rep i).lp.coeFn_toLp

theorem mode_lp (hk : KernelFacts S K) (hm : RealModes S b v) (ht : 0 < t) (i : ℕ) :
    MemLp (applyHeat K t (v i)) 2 := by
  rw [← action_congr (vector_ae hm i)]
  exact action_lp hk ht _

/-- The trace excess of a mode dominates its squared error in L². -/
theorem error_le_gap (hk : KernelFacts S K) (htan : HeatTangent S K)
    (hm : RealModes S b v) (ht : 0 < t) (i : ℕ) :
    ‖act hk ht (hm.vector i) - Real.exp (-t * dirichletEig0 S i) • hm.vector i‖ ^ 2 ≤
      mass (applyHeat K t (v i)) - Real.exp (-(2*t) * dirichletEig0 S i) := by
  have hnorm : ‖act hk ht (hm.vector i)‖ ^ 2 = mass (applyHeat K t (v i)) := by
    rw [act, realNormLp, action_congr (vector_ae hm i)]
  have hv : ‖hm.vector i‖ ^ 2 = 1 := by
    rw [RealModes.vector, realNormLp, (hm.rep i).mass_eq, hm.unit]
  have hsq : Real.exp (-(2*t) * dirichletEig0 S i) =
      Real.exp (-t * dirichletEig0 S i) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [norm_sub_sq_real, hnorm, norm_smul, mul_pow, hv,
    mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_comm (hm.vector i), act_inner hk ht (vector_ae hm i), hsq]
  linarith only [mul_le_mul_of_nonneg_left (tangent_mode hk htan hm ht i)
    (Real.exp_pos (-t * dirichletEig0 S i)).le]

/-- Integrating finite parts of the row expansion gives the needed
upper bound, with no exchange of an infinite sum and an integral. -/
theorem finite_trace (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (hk : KernelFacts S K)
    (hm : RealModes S b v) (ht : 0 < t) (I : Finset ℕ) :
    ∑ i ∈ I, mass (applyHeat K t (v i)) ≤ ∫ x, K (2*t) x x := by
  have hi (i : ℕ) (_ : i ∈ I) : Integrable (fun x => applyHeat K t (v i) x ^ 2) := by
    have h := mode_lp hk hm ht i
    simp only [sq]
    exact h.integrable_mul h
  unfold mass
  rw [← integral_finsetSum I hi]
  refine integral_mono (integrable_finsetSum I hi) (hk.finite (2*t) (by positivity)) fun x => ?_
  obtain ⟨hr, he⟩ := hk.rows t ht x
  have hs := hm.complete hd hS hr.1 hr.2
  exact (hs.summable.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans_eq (hs.tsum_eq.trans he)

/-- An individual nonnegative gap is bounded by the tail of every
finite partial sum that contains its index. -/
theorem gap_zero {a m : ℕ → ℝ} {T : ℝ} (hs : HasSum a T)
    (hle : ∀ i, a i ≤ m i) (hbd : ∀ I : Finset ℕ, ∑ j ∈ I, m j ≤ T) (i : ℕ) :
    m i - a i = 0 := by
  have hlim : Tendsto (fun I : Finset ℕ => ∑ j ∈ I, a j) atTop (𝓝 T) := hs
  have h : T + (m i - a i) ≤ T := by
    apply le_of_tendsto (hlim.add_const (m i - a i))
    filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with I hI
    have hi : i ∈ I := hI (Finset.mem_singleton_self i)
    have hg := Finset.single_le_sum (f := fun j => m j - a j)
      (fun j _ => sub_nonneg.mpr (hle j)) hi
    rw [Finset.sum_sub_distrib] at hg
    linarith only [hbd I, hg]
  exact le_antisymm (by linarith only [h]) (sub_nonneg.mpr (hle i))

theorem act_mode (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (hk : KernelFacts S K)
    (htan : HeatTangent S K) (hm : RealModes S b v) (ht : 0 < t) (i : ℕ) :
    act hk ht (hm.vector i) = Real.exp (-t * dirichletEig0 S i) • hm.vector i := by
  have hz := gap_zero (hk.trace (2*t) (by positivity))
    (m := fun j => mass (applyHeat K t (v j)))
    (fun j => sub_nonneg.mp ((sq_nonneg _).trans (error_le_gap hk htan hm ht j)))
    (finite_trace hd hS hk hm ht) i
  have h := error_le_gap hk htan hm ht i
  rw [hz] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))

end HeatSaturation

/-- The tangent inequality saturates on every mode by the trace identity. -/
theorem basis_action {d : ℕ} {S : Set (Euc d)} {K : Family d} {b : ℕ → Projection.H d}
    {v : ℕ → Euc d → ℝ} (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hk : KernelFacts S K)
    (htan : HeatTangent S K) (hm : UpperTrial.RealModes S b v) : BasisAction S K v := by
  intro t ht i
  have h := HeatSaturation.act_ae hk ht (hm.vector i)
  rw [HeatSaturation.act_mode (by omega) hS hk htan hm ht i,
    HeatSaturation.action_congr (HeatSaturation.vector_ae hm i)] at h
  refine h.symm.trans ?_
  filter_upwards [Lp.coeFn_smul (Real.exp (-t * dirichletEig0 S i)) (hm.vector i),
    HeatSaturation.vector_ae hm i] with x hx hv
  rw [hx, Pi.smul_apply, smul_eq_mul, hv]

end Barrier

end Drum
end
