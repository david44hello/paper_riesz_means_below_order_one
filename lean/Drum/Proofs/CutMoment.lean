-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib
public import Drum.Defs.Trial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false

open Trial

/-!
## The first cutoff moment in the reverse heat comparison

The trial operator in Theorem 3.2 contributes the volume of the momentum
ball at energy `k ^ 2 * x` as the coefficient of the Dirichlet energy.

The measure `Projection.cut` already absorbs the normalization of the
order-one Riesz mean. Consequently the required coefficient is the
integral of `states` itself against this measure.

The cutoff identities used below are proved in `ProjectionCutoff`.
The beta integral is proved in `ProjectionBeta`, and the relation
between the two Weyl constants is proved in `Scale`. The Gamma
recurrence is the corresponding Mathlib identity.

No additional spectral or integration assumptions are needed.
-/

/-! ### Integrability on the support of the cutoff measure -/

/-- Homogeneity of the momentum ball volume at nonnegative energies. -/
private lemma cutFirst_states_scale (d : ℕ) {E x : ℝ}
    (hE : 0 ≤ E) (hx : 0 ≤ x) :
    states d (E * x) = states d E * x ^ ((d : ℝ) / 2) := by
  unfold states
  rw [Real.mul_rpow hE hx, mul_assoc]

/-- The volume coefficient is nonnegative at every nonnegative energy. -/
private lemma cutFirst_states_nonneg (d : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ states d E := by
  unfold states
  exact mul_nonneg (weylConst_pos (σ := 0) le_rfl d).le
    (Real.rpow_nonneg hE _)

/-- The exponent is nonnegative, so the coefficient is continuous
even at the lower endpoint of the cutoff interval. -/
private lemma cutFirst_states_continuous (d : ℕ) (k : ℝ) :
    Continuous (fun x : ℝ => states d (k ^ 2 * x)) := by
  have he : 0 ≤ (d : ℝ) / 2 := by positivity
  have hm : Continuous (fun x : ℝ => k ^ 2 * x) := by fun_prop
  unfold states
  exact continuous_const.mul ((Real.continuous_rpow_const he).comp hm)

/-- On the support of the cutoff law, the full momentum ball gives
a constant majorant for the smaller momentum balls. -/
private lemma cutFirst_states_bound (d : ℕ) (k : ℝ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖states d (k ^ 2 * x)‖ ≤ states d (k ^ 2) := by
  have hc := cutFirst_states_nonneg d (sq_nonneg k)
  have he : 0 ≤ (d : ℝ) / 2 := by positivity
  have hn : 0 ≤ x ^ ((d : ℝ) / 2) :=
    Real.rpow_nonneg hx.1.le _
  have hu : x ^ ((d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hx.1.le hx.2 he
  rw [cutFirst_states_scale d (sq_nonneg k) hx.1.le,
    Real.norm_of_nonneg (mul_nonneg hc hn)]
  exact mul_le_of_le_one_right hc hu

/-- The finite measure argument applies both to the atom at order one
and to the absolutely continuous cutoff measure at larger orders. -/
private lemma cutFirst_integrable (d : ℕ) (k : ℝ) {σ : ℝ}
    (hσ : 1 ≤ σ) :
    Integrable (fun x => states d (k ^ 2 * x))
      (Projection.cut d k σ) := by
  letI : IsFiniteMeasure (Projection.cut d k σ) :=
    Projection.cutFinite d k hσ
  have hm : Measurable (fun x : ℝ => states d (k ^ 2 * x)) :=
    (cutFirst_states_continuous d k).measurable
  refine (integrable_const (states d (k ^ 2))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [Projection.cutSupport d k σ] with x hx
  exact cutFirst_states_bound d k hx

/-! ### The two Weyl constants -/

/-- Cancel the common energy power in the momentum volume and the
order-one semiclassical Riesz mean. -/
private lemma cutFirst_states_ratio (d : ℕ) {E : ℝ} (hE : 0 < E) :
    states d E / Projection.L d E =
      weylConst 0 d / (E * weylConst 1 d) := by
  have hp : 0 < E ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos hE _
  have hfactor :
      weylConst 1 d * (E ^ ((d : ℝ) / 2) * E) =
        (E * weylConst 1 d) * E ^ ((d : ℝ) / 2) := by
    ring
  unfold states Projection.L
  rw [Real.rpow_add hE, Real.rpow_one, hfactor,
    mul_div_mul_right _ _ hp.ne']

/-- The Gamma recurrence for the Weyl constants supplies the factor
`d / 2 + 1` in the order-one trial estimate. -/
private lemma cutFirst_weyl_ratio (d : ℕ) (E : ℝ) :
    weylConst 0 d / (E * weylConst 1 d) =
      ((d : ℝ) / 2 + 1) / E := by
  have hp : 0 < (d : ℝ) / 2 + 1 := by positivity
  have hw : 0 < weylConst 1 d := weylConst_pos zero_le_one d
  have he :
      weylConst 0 d = ((d : ℝ) / 2 + 1) * weylConst 1 d := by
    rw [weyl_one d, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [he, mul_div_mul_right _ _ hw.ne']

/-- At order one the cutoff is concentrated at the full energy. -/
private lemma cutFirst_order_one (d : ℕ) {k : ℝ} (hk : 0 < k) :
    (∫ x, states d (k ^ 2 * x) ∂Projection.cut d k 1) =
      ((d : ℝ) / 2 + 1) / k ^ 2 := by
  rw [Projection.cutOne d hk, mul_one,
    cutFirst_states_ratio d (sq_pos_of_pos hk),
    cutFirst_weyl_ratio d (k ^ 2)]

/-! ### The neighboring beta integrals -/

/-- Decreasing the first beta parameter by one gives the inverse
moment of the normalized beta law with parameters `p + 1` and `q`. -/
private lemma cutFirst_beta_recurrence {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    Projection.B p q / Projection.B (p + 1) q =
      (p + q) / p := by
  have hs : 0 < p + q := add_pos hp hq
  have hb : 0 < Projection.B (p + 1) q :=
    Projection.Bpos (add_pos hp zero_lt_one) hq
  rw [div_eq_div_iff hb.ne' hp.ne']
  unfold Projection.B
  rw [show p + 1 + q = p + q + 1 by ring,
    Real.Gamma_add_one hp.ne', Real.Gamma_add_one hs.ne',
    ← mul_div_assoc (p + q) _ _,
    mul_div_mul_left _ _ hs.ne']
  ring

/-- Specialize the inverse moment to the parameters of the cutoff. -/
private lemma cutFirst_beta_ratio (d : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Projection.B ((d : ℝ) / 2 + 1) (σ - 1) /
        Projection.B (Projection.shape d) (σ - 1) =
      ((d : ℝ) / 2 + σ) / ((d : ℝ) / 2 + 1) := by
  have hp : 0 < (d : ℝ) / 2 + 1 := by positivity
  have hq : 0 < σ - 1 := sub_pos.mpr hσ
  have hshape :
      Projection.shape d = ((d : ℝ) / 2 + 1) + 1 := by
    unfold Projection.shape
    ring
  rw [hshape, cutFirst_beta_recurrence hp hq,
    show (d : ℝ) / 2 + 1 + (σ - 1) = (d : ℝ) / 2 + σ by ring]

/-- Multiplication by the momentum volume turns the unnormalized
cutoff density into the beta density with first parameter `d / 2 + 1`. -/
private lemma cutFirst_beta_integrand (d : ℕ) (k q : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    (1 - x) ^ (q - 1) * states d (k ^ 2 * x) =
      states d (k ^ 2) *
        Projection.weight ((d : ℝ) / 2 + 1) q x := by
  rw [cutFirst_states_scale d (sq_nonneg k) hx]
  unfold Projection.weight
  rw [show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring]
  ring

/-- Evaluate the numerator in the cutoff integration formula using
the beta integral on the open unit interval. -/
private lemma cutFirst_beta_numerator (d : ℕ) (k : ℝ) {q : ℝ}
    (hq : 0 < q) :
    (∫ x, (1 - x) ^ (q - 1) * states d (k ^ 2 * x)
      ∂Projection.unitμ) =
      states d (k ^ 2) * Projection.B ((d : ℝ) / 2 + 1) q := by
  have hp : 0 < (d : ℝ) / 2 + 1 := by positivity
  rw [← Projection.weightIntegral hp hq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact cutFirst_beta_integrand d k q hx.1.le

/-- Separate the semiclassical normalization from the inverse moment
of the beta distribution. -/
private lemma cutFirst_factored (d : ℕ) {k σ : ℝ}
    (hk : 0 < k) (hσ : 1 < σ) :
    (∫ x, states d (k ^ 2 * x) ∂Projection.cut d k σ) =
      (weylConst 0 d / (k ^ 2 * weylConst 1 d)) *
        (Projection.B ((d : ℝ) / 2 + 1) (σ - 1) /
          Projection.B (Projection.shape d) (σ - 1)) := by
  rw [Projection.cutMore d hk hσ,
    cutFirst_beta_numerator d k (sub_pos.mpr hσ),
    ← cutFirst_states_ratio d (sq_pos_of_pos hk),
    div_mul_div_comm]

/-- The factor `d / 2 + 1` cancels between the Weyl ratio and the
inverse beta moment, leaving the coefficient at order `σ`. -/
private lemma cutFirst_order_more (d : ℕ) {k σ : ℝ}
    (hk : 0 < k) (hσ : 1 < σ) :
    (∫ x, states d (k ^ 2 * x) ∂Projection.cut d k σ) =
      ((d : ℝ) / 2 + σ) / k ^ 2 := by
  have hp : 0 < (d : ℝ) / 2 + 1 := by positivity
  rw [cutFirst_factored d hk hσ,
    cutFirst_weyl_ratio d (k ^ 2),
    cutFirst_beta_ratio d hσ,
    div_mul_div_comm,
    mul_comm (k ^ 2) ((d : ℝ) / 2 + 1),
    mul_div_mul_left _ _ hp.ne']

/-- Express the trial coefficient in the time normalization of
Theorem 3.2. -/
private lemma cutFirst_time_scale (d : ℕ) (σ : ℝ) {k : ℝ}
    (hk : 0 < k) :
    ((d : ℝ) / 2 + σ) / k ^ 2 = 6 * timeScale d σ k := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hden : 0 < 12 * k ^ 2 := by positivity
  unfold timeScale
  rw [← mul_div_assoc, div_eq_div_iff hk2.ne' hden.ne']
  ring

/-- The integrated momentum volume is the coefficient `6 s_σ`
in the reverse heat comparison, including the endpoint `σ = 1`. -/
theorem cutFirstMoment_proof : Trial.CutFirstMoment := by
  intro d _hd k σ hk hσ
  refine ⟨cutFirst_integrable d k hσ, ?_⟩
  calc
    (∫ x, states d (k ^ 2 * x) ∂Projection.cut d k σ) =
        ((d : ℝ) / 2 + σ) / k ^ 2 := by
      rcases hσ.eq_or_lt with he | hs
      · subst σ
        exact cutFirst_order_one d hk
      · exact cutFirst_order_more d hk hs
    _ = 6 * timeScale d σ k := cutFirst_time_scale d σ hk

end Drum
end
