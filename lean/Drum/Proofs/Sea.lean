-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib
public import Drum.Defs.Trial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Drum

set_option autoImplicit false

open Classical

/-! ## The volume and first Riesz moment of the trial sea

The geometric input is Mathlib's explicit Euclidean ball volume formula.
The analytic inputs are Fubini's theorem and the real power integral.
The normalization of the first moment uses the previously proved
`Drum.weyl_one`. No additional mathematical hypotheses are needed.
-/

private lemma trialSea_kinetic_nonneg {d : ℕ} (p : Euc d) :
    0 ≤ Trial.kinetic p := by
  unfold Trial.kinetic
  exact sq_nonneg _

private lemma trialSea_kinetic_continuous (d : ℕ) :
    Continuous (Trial.kinetic (d := d)) := by
  change Continuous (fun p : Euc d => (2 * Real.pi * ‖p‖) ^ 2)
  fun_prop

private lemma trialSea_open (d : ℕ) (E : ℝ) :
    IsOpen (Trial.sea d E) := by
  unfold Trial.sea
  exact isOpen_lt (trialSea_kinetic_continuous d) continuous_const

private lemma trialSea_mono (d : ℕ) {t E : ℝ} (ht : t ≤ E) :
    Trial.sea d t ⊆ Trial.sea d E := by
  intro p hp
  change Trial.kinetic p < t at hp
  change Trial.kinetic p < E
  exact hp.trans_le ht

/-- The Fourier convention gives a momentum radius of `√E / (2π)`. -/
private lemma trialSea_eq_ball (d : ℕ) {E : ℝ} (hE : 0 < E) :
    Trial.sea d E =
      Metric.ball (0 : Euc d) (Real.sqrt E / (2 * Real.pi)) := by
  ext p
  rw [Trial.sea, Set.mem_setOf_eq, Trial.kinetic, Metric.mem_ball,
    dist_zero_right, lt_div_iff₀ (by positivity), mul_comm ‖p‖]
  have ha : 0 ≤ 2 * Real.pi * ‖p‖ := by positivity
  have hb : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hs : 0 < Real.sqrt E + 2 * Real.pi * ‖p‖ :=
    add_pos_of_pos_of_nonneg hb ha
  constructor
  · intro h
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) hs.le
    nlinarith only [h, hh, Real.sq_sqrt hE.le]
  · intro h
    have hh := mul_pos (sub_pos.mpr h) hs
    nlinarith only [hh, Real.sq_sqrt hE.le]

private lemma trialSea_finite (d : ℕ) {E : ℝ} (hE : 0 < E) :
    volume (Trial.sea d E) < ⊤ := by
  rw [trialSea_eq_ball d hE]
  exact Metric.isBounded_ball.measure_lt_top

private lemma trialSea_half_power (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((d : ℝ) / 2) = (Real.sqrt x) ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- Mathlib's Euclidean ball formula, expressed using real volume. -/
private lemma trialSea_ball_volume (d : ℕ) (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) :
    vol (Metric.ball (0 : Euc d) r) =
      (r * Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hπ : Real.pi ^ ((d : ℝ) / 2) = (Real.sqrt Real.pi) ^ d :=
    trialSea_half_power d Real.pi_pos.le
  rw [vol, EuclideanSpace.volume_ball] <;> try positivity
  simp (disch := positivity) [Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal, hπ, mul_pow,
    add_comm (1 : ℝ) ((d : ℝ) / 2)]
  <;> ring

private lemma trialSea_radius_normalization (E : ℝ) :
    Real.sqrt E / (2 * Real.pi) * Real.sqrt Real.pi =
      Real.sqrt E / Real.sqrt (4 * Real.pi) := by
  have hfour : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfour, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  calc
    Real.sqrt E * Real.sqrt Real.pi * (2 * Real.sqrt Real.pi) =
        Real.sqrt E * (2 * (Real.sqrt Real.pi) ^ 2) := by ring
    _ = Real.sqrt E * (2 * Real.pi) := by
      rw [Real.sq_sqrt Real.pi_pos.le]

/-- The state count is the momentum volume with the order-zero Weyl
constant. -/
private lemma trialSea_volume (d : ℕ) (hd : 1 ≤ d)
    {E : ℝ} (hE : 0 < E) :
    vol (Trial.sea d E) = Trial.states d E := by
  have hr : 0 < Real.sqrt E / (2 * Real.pi) := by positivity
  rw [trialSea_eq_ball d hE, trialSea_ball_volume d hd hr,
    trialSea_radius_normalization, div_pow]
  unfold Trial.states weylConst
  rw [add_zero, Real.Gamma_one, add_comm (1 : ℝ) ((d : ℝ) / 2),
    trialSea_half_power d (show 0 ≤ 4 * Real.pi by positivity),
    trialSea_half_power d hE.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  <;> ring

/-- On the sea the energy deficit lies between zero and `E`. -/
private lemma trialSea_integrable (d : ℕ) {E : ℝ} (hE : 0 < E) :
    IntegrableOn (fun p => E - Trial.kinetic p) (Trial.sea d E) := by
  have hc : Continuous (fun p : Euc d => E - Trial.kinetic p) :=
    continuous_const.sub (trialSea_kinetic_continuous d)
  have hi : Integrable (fun _ : Euc d => E)
      (volume.restrict (Trial.sea d E)) :=
    integrableOn_const (trialSea_finite d hE).ne
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (trialSea_open d E).measurableSet] with p hp
  change Trial.kinetic p < E at hp
  change ‖E - Trial.kinetic p‖ ≤ E
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.le)]
  exact sub_le_self E (trialSea_kinetic_nonneg p)

/-! ## Layer cake on the finite momentum and energy rectangle

The kernel is the indicator of the open region `kinetic p < t`.
Its vertical sections have length `E - kinetic p` on the sea, and its
horizontal sections have volume `states d t` for `0 < t ≤ E`.
-/

private def trialSea_layer {d : ℕ} (p : Euc d) (t : ℝ) : ℝ :=
  {z : Euc d × ℝ | Trial.kinetic z.1 < z.2}.indicator
    (fun _ => (1 : ℝ)) (p, t)

private lemma trialSea_layer_measurable (d : ℕ) :
    MeasurableSet {z : Euc d × ℝ | Trial.kinetic z.1 < z.2} := by
  have hc : Continuous (fun z : Euc d × ℝ => Trial.kinetic z.1) :=
    (trialSea_kinetic_continuous d).comp continuous_fst
  exact (isOpen_lt hc continuous_snd).measurableSet

/-- Integrability on the product follows from the finite volumes of
both factors and measurability of the kinetic inequality. -/
private lemma trialSea_layer_integrable (d : ℕ) {E : ℝ} (hE : 0 < E) :
    Integrable (Function.uncurry (trialSea_layer (d := d)))
      ((volume.restrict (Trial.sea d E)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) E))) := by
  have hp : Integrable (fun _ : Euc d => (1 : ℝ))
      (volume.restrict (Trial.sea d E)) :=
    integrableOn_const (trialSea_finite d hE).ne
  have htfin : volume (Set.Ioc (0 : ℝ) E) ≠ ⊤ := by
    simp [Real.volume_Ioc]
  have ht : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) E)) :=
    integrableOn_const htfin
  have hprod := hp.mul_prod ht
  simp only [mul_one] at hprod
  exact hprod.indicator (trialSea_layer_measurable d)

/-- Integrating over the energy variable gives the deficit at a fixed
momentum in the sea. -/
private lemma trialSea_vertical_section {d : ℕ} {E : ℝ} {p : Euc d}
    (hp : p ∈ Trial.sea d E) :
    (∫ t in Set.Ioc (0 : ℝ) E, trialSea_layer p t) =
      E - Trial.kinetic p := by
  change Trial.kinetic p < E at hp
  have h0 := trialSea_kinetic_nonneg p
  have hk : (fun t : ℝ => trialSea_layer p t) =
      (Set.Ioi (Trial.kinetic p)).indicator (fun _ => (1 : ℝ)) := by
    funext t
    by_cases h : Trial.kinetic p < t
    · simp [trialSea_layer, Set.indicator, h]
    · simp [trialSea_layer, Set.indicator, h]
  have hset : Set.Ioc (0 : ℝ) E ∩ Set.Ioi (Trial.kinetic p) =
      Set.Ioc (Trial.kinetic p) E := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨lt_of_le_of_lt h0 h.1, h.2⟩, h.1⟩⟩
  rw [hk, setIntegral_indicator measurableSet_Ioi, hset,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.le)]

/-- Integrating over momentum gives the volume of the smaller sea. -/
private lemma trialSea_horizontal_section (d : ℕ) {t E : ℝ}
    (ht : t ≤ E) :
    (∫ p in Trial.sea d E, trialSea_layer p t) =
      vol (Trial.sea d t) := by
  have hk : (fun p : Euc d => trialSea_layer p t) =
      (Trial.sea d t).indicator (fun _ => (1 : ℝ)) := by
    funext p
    by_cases h : Trial.kinetic p < t
    · simp [trialSea_layer, Trial.sea, Set.indicator, h]
    · simp [trialSea_layer, Trial.sea, Set.indicator, h]
  have hsub : Trial.sea d t ⊆ Trial.sea d E :=
    trialSea_mono d ht
  rw [hk, setIntegral_indicator (trialSea_open d t).measurableSet,
    Set.inter_eq_self_of_subset_right hsub, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, vol]

/-- Fubini changes the first moment into the integral of the state
count over all positive intermediate energies. -/
private lemma trialSea_layer_cake (d : ℕ) (hd : 1 ≤ d)
    {E : ℝ} (hE : 0 < E) :
    (∫ p in Trial.sea d E, E - Trial.kinetic p) =
      ∫ t in Set.Ioc (0 : ℝ) E, Trial.states d t := by
  have hi := trialSea_layer_integrable d hE
  calc
    (∫ p in Trial.sea d E, E - Trial.kinetic p) =
        ∫ p in Trial.sea d E,
          ∫ t in Set.Ioc (0 : ℝ) E, trialSea_layer p t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (trialSea_open d E).measurableSet] with p hp
      exact (trialSea_vertical_section hp).symm
    _ = ∫ t in Set.Ioc (0 : ℝ) E,
          ∫ p in Trial.sea d E, trialSea_layer p t :=
      integral_integral_swap (f := trialSea_layer (d := d)) hi
    _ = ∫ t in Set.Ioc (0 : ℝ) E, Trial.states d t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (trialSea_horizontal_section d ht.2).trans
        (trialSea_volume d hd ht.1)

/-- The power integral supplies the factor `1 / (d / 2 + 1)`.
The identity `weyl_one` absorbs this factor into the Weyl constant. -/
private lemma trialSea_integral_states (d : ℕ) {E : ℝ} (hE : 0 < E) :
    (∫ t in Set.Ioc (0 : ℝ) E, Trial.states d t) =
      Projection.L d E := by
  have hq : 0 ≤ (d : ℝ) / 2 := by positivity
  have hq' : (-1 : ℝ) < (d : ℝ) / 2 := by linarith
  have hq1 : (d : ℝ) / 2 + 1 ≠ 0 := by linarith
  unfold Trial.states Projection.L
  rw [← intervalIntegral.integral_of_le hE.le,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hq'), Real.zero_rpow hq1,
    sub_zero, weyl_one d]
  simp only [div_eq_mul_inv]
  <;> ring

/-- The trial sea has the semiclassical state count and first Riesz
moment, with the normalization corresponding to kinetic energy
`(2π‖p‖)²`. -/
theorem seaIdentities_proof : Trial.SeaIdentities := by
  intro d hd E hE
  refine ⟨trialSea_open d E, trialSea_finite d hE,
    trialSea_volume d hd hE, trialSea_integrable d hE, ?_⟩
  exact (trialSea_layer_cake d hd hE).trans
    (trialSea_integral_states d hE)

end Drum
end
