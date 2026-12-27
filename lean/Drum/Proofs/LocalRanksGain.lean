-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksFixed
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}

theorem pred_le (hU : IsFiniteVolOpen U) {y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : predict U x ≤ predict U y :=
  Real.rpow_le_rpow (div_nonneg hx (base_pos hU).le)
    (div_le_div_of_nonneg_right hxy (base_pos hU).le) (by positivity)

theorem shift_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {y M : ℝ}
    (hM : 0 ≤ M) (hx : 0 < x) (hxy : x ≤ y) :
    boundaryShift U M x ≤ boundaryShift U M y := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold boundaryShift
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (pred_pos hU hx).le (pred_le hU hx.le hxy) (by linarith))
    (mul_nonneg (weylConst_pos le_rfl _).le hM)) (by norm_num)

theorem ratio_pos (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    (hx : 0 < x) : 0 < correctionRatio U x :=
  div_pos (mul_pos (coeff_pos le_rfl) hM)
    (mul_pos hU.vol_pos (Real.sqrt_pos.mpr (pred_pos hU hx)))

theorem ratio_anti (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    {y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : correctionRatio U y ≤ correctionRatio U x :=
  div_le_div_of_nonneg_left (mul_pos (coeff_pos le_rfl) hM).le
    (mul_pos hU.vol_pos (Real.sqrt_pos.mpr (pred_pos hU hx)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pred_le hU hx.le hxy)) hU.vol_pos.le)

theorem step_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    {y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * correctionRatio U x ≤ y * correctionRatio U y := by
  unfold correctionRatio
  rw [shift_eq hd hU hx, shift_eq hd hU (hx.trans_le hxy)]
  exact shift_mono hd hU hM.le hx hxy


theorem riesz_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {σ E F : ℝ}
    (hσ : 0 ≤ σ) (hle : E ≤ F) : riesz U σ E ≤ riesz U σ F := by
  have hd1 : 1 ≤ d := by omega
  unfold riesz
  split
  · norm_cast
    by_contra! bad
    have hp : 1 ≤ dirichletCount U E := by omega
    exact (not_lt.mpr hle) (((dirichletCount_lt_iff_lt_eig hd1 hU hp).mp bad).trans_le
      ((le_dirichletCount_iff_eig_le hd1 hU hp).mp le_rfl))
  next h =>
    have hσ' : 0 < σ := hσ.lt_of_ne (Ne.symm h)
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((dirichletEig0_tendsto_atTop hd1 hU).eventually (eventually_ge_atTop F))
    have cut (z : ℝ) (hz : z ≤ F) :
        (∑' j, max (z - dirichletEig0 U j) 0 ^ σ) =
        ∑ j ∈ Finset.range n, max (z - dirichletEig0 U j) 0 ^ σ := by
      apply tsum_eq_sum
      intro j hj
      have hjn : n ≤ j := le_of_not_gt (mt Finset.mem_range.mpr hj)
      rw [max_eq_right (sub_nonpos.mpr (hz.trans (hn j hjn))), Real.zero_rpow hσ'.ne']
    unfold rieszMean
    split
    · exact le_rfl
    rw [cut E hle, cut F le_rfl]
    exact Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (sub_le_sub_right hle _) le_rfl) hσ


/-- Normalizing factor for an order-σ Riesz mean. -/
def denom (d : ℕ) (σ E : ℝ) := weylConst σ d * E ^ ((d : ℝ) / 2 + σ)

def mainTerm (U : Set (Euc d)) (σ E : ℝ) :=
  surfaceCoeff d σ * sizeAtOne U * E ^ (-(1 : ℝ) / 2)

variable {σ E F ε : ℝ}

theorem denom_pos (d : ℕ) (hσ : 0 ≤ σ) (hE : 0 < E) : 0 < denom d σ E :=
  mul_pos (weylConst_pos hσ _) (Real.rpow_pos_of_pos hE _)

theorem term_pos (hM : 0 < sizeAtOne U) (hσ : 0 ≤ σ) (hE : 0 < E) :
    0 < mainTerm U σ E :=
  mul_pos (mul_pos (coeff_pos hσ) hM) (Real.rpow_pos_of_pos hE _)

theorem term_mul (U : Set (Euc d)) (hσ : 0 ≤ σ) (hE : 0 < E) :
    mainTerm U σ E * denom d σ E =
      weylConst σ (d - 1) * sizeAtOne U / 4 * E ^ (((d : ℝ) - 1) / 2 + σ) := by
  have hw : weylConst σ d ≠ 0 := (weylConst_pos hσ _).ne'
  unfold mainTerm surfaceCoeff denom
  rw [show ((d : ℝ) - 1) / 2 + σ = -1 / 2 + ((d : ℝ) / 2 + σ) by ring,
    Real.rpow_add hE (-(1 : ℝ) / 2)]
  field_simp

theorem def_mul (U : Set (Euc d)) (hσ : 0 ≤ σ) (hE : 0 < E) :
    deficit U σ E * denom d σ E = vol U * denom d σ E - riesz U σ E := by
  change (vol U - riesz U σ E / denom d σ E) * _ = _
  rw [sub_mul, div_mul_cancel₀ _ (denom_pos d hσ hE).ne']

theorem term_zero (hU : IsFiniteVolOpen U) (hx : 0 < x) :
    mainTerm U 0 (predict U x) = vol U * correctionRatio U x := by
  have hp := pred_pos hU hx
  have hv := hU.vol_pos
  unfold mainTerm correctionRatio
  rw [neg_div, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem term_mono (hd : 2 ≤ d) (hM : 0 < sizeAtOne U)
    (hσ : 0 ≤ σ) (hE : 0 < E) (hle : E ≤ F) :
    mainTerm U σ E * denom d σ E ≤ mainTerm U σ F * denom d σ F := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [term_mul U hσ hE, term_mul U hσ (hE.trans_le hle)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE.le hle (by linarith))
    (div_nonneg (mul_pos (weylConst_pos hσ _) hM).le (by norm_num))

theorem denom_ratio (hσ : 0 ≤ σ) (hE : 0 < E) (hF : 0 < F) (hd : 2 ≤ d) :
    denom d σ E / denom d σ F =
    ((E / F) ^ ((d : ℝ) / 2)) ^ (1 + σ / ((d : ℝ) / 2)) := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold denom
  rw [mul_div_mul_left _ _ (weylConst_pos hσ d).ne',
    ← Real.div_rpow hE.le hF.le, ← Real.rpow_mul (div_pos hE hF).le,
    mul_add, mul_one, mul_div_cancel₀ σ (by positivity : (d : ℝ) / 2 ≠ 0)]


theorem gamma_compare {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Real.Gamma (a + s) * Real.Gamma (a + 1 / 2) ≤
    Real.Gamma a * Real.Gamma (a + 1 / 2 + s) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp
  have hb : a + 1 / 2 + s ∈ Set.Ioi (0 : ℝ) := show 0 < _ by positivity
  have h1 := Real.convexOn_log_Gamma.secant_mono_aux1 (Set.mem_Ioi.mpr ha) hb
    (by linarith : a < a + s) (by linarith)
  have h2 := Real.convexOn_log_Gamma.secant_mono_aux1 (Set.mem_Ioi.mpr ha) hb
    (by linarith : a < a + 1 / 2) (by linarith)
  simp only [Function.comp_apply] at h1 h2
  have h3 := Real.Gamma_pos_of_pos ha
  have h4 := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 + s by positivity)
  have h5 := Real.Gamma_pos_of_pos (show 0 < a + s by positivity)
  have h6 := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by positivity)
  apply (Real.log_le_log_iff (mul_pos h5 h6) (mul_pos h3 h4)).mp
  rw [Real.log_mul h5.ne' h6.ne', Real.log_mul h3.ne' h4.ne']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 / 2 + s)
  linarith only [h1, h2]

theorem coeff_le (hd : 2 ≤ d) (hσ : 0 ≤ σ) : surfaceCoeff d 0 ≤ surfaceCoeff d σ := by
  let a := 1 + ((d - 1 : ℕ) : ℝ) / 2
  have ha : 0 < a := by unfold a; positivity
  have hd' : 1 + (d : ℝ) / 2 = a + 1 / 2 := by
    unfold a
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  have h0 := Real.Gamma_pos_of_pos ha
  have h1 := Real.Gamma_pos_of_pos (show 0 < a + σ by positivity)
  have h2 := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by positivity)
  have h3 := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 + σ by positivity)
  have h4 := Real.Gamma_pos_of_pos (show 0 < 1 + σ by positivity)
  have h5 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 by norm_num)
  have h6 : 0 < 4 * Real.pi := by positivity
  unfold surfaceCoeff weylConst
  rw [add_zero, show 1 + σ + ((d - 1 : ℕ) : ℝ) / 2 = a + σ by unfold a; ring,
    show 1 + σ + (d : ℝ) / 2 = a + 1 / 2 + σ by linarith, hd']
  change Real.Gamma 1 / (_ * Real.Gamma a) / _ ≤ _
  field_simp
  convert gamma_compare ha hσ using 1 <;> ring_nf



/-- The Bernoulli estimate for the relative loss in the denominator. -/
theorem loss_bound (hd : 2 ≤ d) (hσ : 0 ≤ σ) (hσ' : σ ≤ ε / 8)
    (hε : 0 < ε) (hE : 0 < E) (hle : E ≤ F)
    {q : ℝ} (hq : 0 ≤ q) (h : 1 - (1 - ε / 2) * q ≤ (E / F) ^ ((d : ℝ) / 2)) :
    1 - denom d σ E / denom d σ F ≤ (1 - 3 * ε / 8) * q := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hF := hE.trans_le hle
  rw [denom_ratio hσ hE hF hd]
  let r := (E / F) ^ ((d : ℝ) / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hE hF) _
  have hν : 0 ≤ σ / ((d : ℝ) / 2) := by positivity
  have hσν : σ / ((d : ℝ) / 2) ≤ ε / 8 :=
    (div_le_self hσ (by linarith)).trans hσ'
  have hh := one_add_mul_self_le_rpow_one_add
    (by linarith : -1 ≤ r - 1) (by linarith : 1 ≤ 1 + σ / ((d : ℝ) / 2))
  rw [show 1 + (r - 1) = r by ring] at hh
  have h1 := mul_le_mul_of_nonneg_left (show 1 - r ≤ (1 - ε / 2) * q by
    change 1 - (1 - ε / 2) * q ≤ r at h
    linarith) (show 0 ≤ 1 + σ / ((d : ℝ) / 2) by positivity)
  have h2 : (1 + σ / ((d : ℝ) / 2)) * (1 - ε / 2) ≤ 1 - 3 * ε / 8 := by
    nlinarith [mul_nonneg hν hε.le]
  change 1 - r ^ (1 + σ / ((d : ℝ) / 2)) ≤ _
  linarith only [hh, h1, mul_le_mul_of_nonneg_right h2 hq]


theorem transfer (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hM : 0 < sizeAtOne U) (hε : 0 < ε) (he : ε < 1 / 2)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ ε / 8) (hE : 0 < E) (hle : E ≤ F)
    (hA : surfaceCoeff d 0 ≤ surfaceCoeff d σ)
    (hstart : (1 - ε / 6) * mainTerm U σ F ≤ deficit U σ F)
    {q : ℝ} (hq : 0 ≤ q) (hQ : vol U * q = mainTerm U 0 F)
    (hnear : 1 - (1 - ε / 2) * q ≤ (E / F) ^ ((d : ℝ) / 2)) :
    ε / 8 * mainTerm U σ E ≤ deficit U σ E := by
  have hF := hE.trans_le hle
  have hw := denom_pos d hσ hF
  have hm := term_pos hM hσ hF
  have ha : vol U * q ≤ mainTerm U σ F := by
    rw [hQ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hM.le)
      (Real.rpow_pos_of_pos hF _).le
  have hloss : vol U * (denom d σ F - denom d σ E) ≤
      (1 - 3 * ε / 8) * mainTerm U σ F * denom d σ F := by
    have h := (le_div_iff₀ hw).mp (show
      (1 - (1 - 3 * ε / 8) * q) ≤ denom d σ E / denom d σ F by
        linarith only [loss_bound hd hσ hσ' hε hE hle hq hnear])
    have h1 := mul_le_mul_of_nonneg_left h hU.vol_pos.le
    have h2 := mul_le_mul_of_nonneg_right ha
      (mul_nonneg (by linarith : 0 ≤ 1 - 3 * ε / 8) hw.le)
    linarith only [h1, h2]
  apply le_of_mul_le_mul_right _ (denom_pos d hσ hE)
  have hsmall := mul_le_mul_of_nonneg_left (term_mono hd hM hσ hE hle)
    (show 0 ≤ ε / 8 by positivity)
  have hb := mul_le_mul_of_nonneg_right hstart hw.le
  rw [def_mul U hσ hF] at hb
  rw [def_mul U hσ hE]
  linarith only [hb, hsmall, hloss, riesz_mono hd hU hσ hle,
    mul_pos hε (mul_pos hm hw)]


theorem rank_fraction (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hx : 0 < x) {y : ℝ} (hy : 0 < y) (hle : predict U y ≤ E) :
    y / x ≤ (E / predict U x) ^ ((d : ℝ) / 2) := by
  have hy' := pred_pos hU hy
  have hx' := pred_pos hU hx
  rw [Real.div_rpow (hy'.trans_le hle).le hx'.le]
  have h := Real.rpow_le_rpow hy'.le hle (by positivity : (0 : ℝ) ≤ d / 2)
  apply le_trans _ (div_le_div_of_nonneg_right h (Real.rpow_pos_of_pos hx' _).le)
  rw [← mul_div_mul_left (predict U y ^ ((d : ℝ) / 2)) _ (base_pos hU).ne', pred_rank hd hU hy, pred_rank hd hU hx]

def lower (U : Set (Euc d)) (ε x : ℝ) :=
  x - (1 - ε / 2) * (x * correctionRatio U x)

def upper (U : Set (Euc d)) (ε x : ℝ) :=
  x - (1 - 3 * ε / 4) * (x * correctionRatio U x)

/-- At x, the record supplies only the small-order deficit, at one energy. -/
def RecordEstimate (U : Set (Euc d)) (ε δ x : ℝ) :=
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ δ →
    (1 - ε / 6) * mainTerm U σ (predict U x) ≤ deficit U σ (predict U x)

theorem count_record (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hM : 0 < sizeAtOne U) (hε : 0 < ε) (hx : 0 < x)
    {δ : ℝ} (hδ : 0 < δ) (hrec : RecordEstimate U ε δ x) :
    (dirichletCount U (predict U x) : ℝ) < lower U ε x := by
  have h := hrec 0 le_rfl hδ.le
  rw [term_zero hU hx] at h
  have he := pred_pos hU hx
  have hden := denom_pos d (σ := 0) le_rfl he
  have hvol : vol U * denom d 0 (predict U x) = x := by
    unfold denom
    rw [add_zero, ← mul_assoc, mul_comm (vol U)]
    exact pred_rank hd hU hx
  have hh := mul_le_mul_of_nonneg_right h hden.le
  rw [def_mul U le_rfl he, hvol, riesz, ite_eq_left rfl] at hh
  unfold lower
  have hq := ratio_pos hU hM hx
  linarith only [hh, mul_pos hε (mul_pos hx hq),
    congrArg (fun y => (1 - ε / 6) * correctionRatio U x * y) hvol]


theorem record_gain (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hM : 0 < sizeAtOne U) (hε : 0 < ε) (he : ε < 1 / 2) (hx : 0 < x)
    {δ : ℝ} (hδ : δ ≤ ε / 8) (hrec : RecordEstimate U ε δ x)
    {y : ℝ} (hy : 0 < y) (hlo : lower U ε x ≤ y)
    (hE : predict U y ≤ E) (hle : E ≤ predict U x)
    (hσ : 0 ≤ σ) (hs : σ ≤ δ) : ε / 8 * mainTerm U σ E ≤ deficit U σ E := by
  apply transfer hd hU hM hε he hσ (hs.trans hδ) ((pred_pos hU hy).trans_le hE) hle
    (coeff_le hd hσ) (hrec σ hσ hs) (ratio_pos hU hM hx).le (term_zero hU hx).symm
  apply le_trans _ (rank_fraction hd hU hx hy hE)
  rw [le_div_iff₀ hx]
  unfold lower at hlo
  linarith only [hlo]

theorem upper_gain (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hM : 0 < sizeAtOne U) (hε : 0 < ε) (he : ε < 1 / 2) (hx : 0 < x)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ upper U ε x) :
    predict U (y * (1 + (1 - ε) * correctionRatio U y)) ≤ predict U x := by
  have hm := mul_pos hx (ratio_pos hU hM hx)
  have h1 : 0 < 1 - 3 * ε / 4 := by linarith
  unfold upper at hu
  have hyx : y ≤ x := by linarith only [hu, mul_pos h1 hm]
  have h2 : 0 < 1 - ε := by linarith
  have hq := ratio_pos hU hM hy
  apply pred_le hU (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (step_mono hd hU hM hy hyx) h2.le
  linarith only [h3, hu, mul_pos hε hm]



theorem weyl_min (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Set.Icc (0 : ℝ) 1, c ≤ weylConst σ d := by
  have hcont : ContinuousOn (fun s => weylConst s d) (Set.Icc (0 : ℝ) 1) := by
    apply continuousOn_of_forall_continuousAt
    intro s hs
    have hs0 := hs.1
    have hg : ∀ x : ℝ, 0 < x → ContinuousAt Real.Gamma x :=
      fun x hx => (Real.differentiableAt_Gamma (fun m => by
        have : (0 : ℝ) ≤ m := by positivity
        linarith)).continuousAt
    unfold weylConst
    apply ContinuousAt.div
    · exact (hg _ (by positivity : 0 < 1 + s)).comp (by fun_prop)
    · apply ContinuousAt.mul continuousAt_const
      exact (hg _ (by positivity : 0 < 1 + s + (d : ℝ) / 2)).comp
        (f := fun s : ℝ => 1 + s + (d : ℝ) / 2) (by fun_prop)
    · positivity
  obtain ⟨s, hs, hw⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  exact ⟨_, weylConst_pos hs.1 d, fun _ h => hw h⟩

/-- The rank Riemann sum loses at most one summand. -/
def RiemannBound : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {σ E : ℝ}, 0 ≤ σ → σ ≤ 1 → 0 < E →
      vol U * denom d σ E ≤ discrete U σ E + E ^ σ

def Large (U : Set (Euc d)) (ε : ℝ) :=
  ∀ σ ∈ Set.Icc (0 : ℝ) 1, 1 < ε / 8 * (weylConst σ (d - 1) * sizeAtOne U / 4)

theorem eventually_large {V : ℕ → Set (Euc d)} (hε : 0 < ε)
    (ht : Tendsto (fun i => sizeAtOne (V i)) atTop atTop) :
    ∀ᶠ i in atTop, Large (V i) ε := by
  obtain ⟨c,hc,h⟩ := weyl_min (d - 1)
  filter_upwards [ht.eventually (eventually_gt_atTop (32 / (ε * c)))] with i hi
  have hm : 0 < sizeAtOne (V i) := lt_trans (by positivity) hi
  intro s hs
  have hh := (div_lt_iff₀ (by positivity : 0 < ε * c)).mp hi
  linarith only [hh, mul_le_mul_of_nonneg_right (h s hs) (mul_pos hε hm).le]

theorem discrete_gain (riemann : RiemannBound) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hlarge : Large U ε) (hσ : 0 ≤ σ) (hs : σ ≤ 1) (hE : 1 ≤ E)
    (hdef : ε / 8 * mainTerm U σ E ≤ deficit U σ E) : riesz U σ E < discrete U σ E := by
  have hpos : 0 < E := by linarith
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := mul_le_mul_of_nonneg_right hdef (denom_pos d hσ hpos).le
  rw [def_mul U hσ hpos, mul_assoc, term_mul U hσ hpos] at h
  have hstrict := mul_lt_mul_of_pos_right (hlarge σ ⟨hσ,hs⟩)
    (Real.rpow_pos_of_pos hpos (((d : ℝ) - 1) / 2 + σ))
  have hpow := Real.rpow_le_rpow_of_exponent_le hE
    (show σ ≤ ((d : ℝ) - 1) / 2 + σ by linarith)
  linarith only [h, hstrict, hpow, riemann hd hU hσ hs hpos]

theorem pred_one (hU : IsFiniteVolOpen U) : predict U (baseRank U) = 1 := by
  unfold predict
  rw [show weylConst 0 d * vol U = baseRank U from rfl, div_self (base_pos hU).ne',
    Real.one_rpow]

def Medium (U : Set (Euc d)) (b δ : ℝ) :=
  ∀ E ∈ Set.Icc 1 (predict U (b * baseRank U)), ∀ σ ∈ Set.Icc δ 1,
    1 / 2 * mainTerm U σ E ≤ deficit U σ E

theorem local_of_record (disc : DiscreteComparison) (riemann : RiemannBound)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    (hN : 1 < baseRank U) (hlarge : Large U ε) (hε : 0 < ε) (he : ε < 1 / 2)
    {b δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ ε / 8) (hmid : Medium U b δ)
    (hx : 0 < x) (hx' : x ≤ b * baseRank U) (hrec : RecordEstimate U ε δ x)
    {j : ℕ} (hj : baseRank U ≤ j) (hlo : lower U ε x ≤ j) (hhi : j ≤ upper U ε x) :
    LocalGain U ε j := by
  have hj' : (1 : ℝ) < j := hN.trans_le hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hjn : 1 ≤ j := by exact_mod_cast hj'.le
  have hcount : dirichletCount U (predict U x) < j := by
    exact_mod_cast (count_record hd hU hM hε hx hδ hrec).trans_le hlo
  have hgain := upper_gain hd hU hM hε he hx hj0 hhi
  refine ⟨shift_eq hd hU hj0 _, hgain.trans_lt
    ((dirichletCount_lt_iff_lt_eig (by omega) hU hjn).mp hcount), ?_⟩
  intro E hE s hs
  have h1 : 1 ≤ E := (pred_one hU).symm.le.trans
    ((pred_le hU (base_pos hU).le hj).trans hE.1)
  have hpos : 0 < E := by linarith
  have hl := hE.2.trans hgain
  have hdef : s ≤ 1 → ε / 8 * mainTerm U s E ≤ deficit U s E := by
    intro hs1
    rcases le_total s δ with h|h
    · exact record_gain hd hU hM hε he hx hδ' hrec hj0 hlo hE.1 hl hs h
    exact (mul_le_mul_of_nonneg_right (by linarith : ε / 8 ≤ 1 / 2)
      (term_pos hM hs hpos).le).trans
      (hmid E ⟨h1, hl.trans (pred_le hU hx.le hx')⟩ s ⟨h,hs1⟩)
  refine ⟨?_, fun h => by simpa only [mainTerm, mul_assoc] using hdef h⟩
  rcases le_or_gt s 1 with h|h
  · exact discrete_gain riemann hd hU hlarge hs h h1 (hdef h)
  have hc := (disc hd hU (Real.sqrt_pos.mpr hpos) (by linarith : 19 / 20 ≤ s)).2
  rw [Real.sq_sqrt hpos.le] at hc
  exact hc ((pred_strict hd hU zero_le_one hj').trans_le hE.1)

end LocalRanks
end Drum
end
