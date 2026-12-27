-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksGap

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}


variable {σ E b ε η t : ℝ} {S : Set (Euc d)}

/-- The V-based deficit for the larger domain. -/
def adjusted (U S : Set (Euc d)) (σ E : ℝ) :=
  deficit S σ E - (vol S - vol U)

/-- The enlargement estimate from A6, in relative form on positive compact windows.
The first term uses the smaller volume. The last uses the larger volume. -/
def Approx (U S : Set (Euc d)) (η σ E : ℝ) :=
  (1 - η) * mainTerm U σ E ≤ adjusted U S σ E ∧
    deficit S σ E ≤ (1 + η) * mainTerm U σ E

def SharpEnlargement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (U i)) →
    Flat U → ∃ S : ℕ → Set (Euc d),
      (∀ i, IsFiniteVolOpen (S i) ∧ U i ⊆ S i) ∧
      ∀ a B δ η : ℝ, 0 < a → a ≤ B → 0 < δ → 0 < η →
        ∀ᶠ i in atTop, ∀ E ∈ Set.Icc a B, ∀ σ ∈ Set.Icc δ 1, Approx (U i) (S i) η σ E

theorem adjusted_le (hS : IsFiniteVolOpen S) (hsub : U ⊆ S) (σ E : ℝ) :
    adjusted U S σ E ≤ deficit S σ E := by
  have hv : vol U ≤ vol S := ENNReal.toReal_mono hS.2.2.ne (measure_mono hsub)
  exact sub_le_self _ (sub_nonneg.mpr hv)

theorem adjusted_mul (U S : Set (Euc d)) (hσ : 0 ≤ σ) (hE : 0 < E) :
    adjusted U S σ E * denom d σ E = gap U S 0 σ E := by
  unfold adjusted gap
  rw [sub_mul,def_mul S hσ hE]
  ring

theorem term_denom (hd : 2 ≤ d) (U : Set (Euc d)) (hσ : 0 ≤ σ) (hE : 0 < E) :
    mainTerm U σ E * denom d σ E = sizeAtOne U / 4 * denom (d - 1) σ E := by
  rw [term_mul U hσ hE]
  unfold denom
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  ring

theorem medium_of_approx (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hS : IsFiniteVolOpen S) (hsub : U ⊆ S) {δ : ℝ} (hδ : 0 < δ)
    (happ : ∀ E ∈ Set.Icc 1 (atRank d b), ∀ σ ∈ Set.Icc δ 1, Approx U S (1 / 2) σ E) :
    Medium U b δ := by
  intro E hE s hs
  rw [predict_scaled hU] at hE
  have hs' := (hδ.trans_le hs.1).le
  have hE' := zero_lt_one.trans_le hE.1
  have h := (happ E hE s hs).1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  apply h.trans
  apply le_of_mul_le_mul_right _ (denom_pos d hs' hE')
  rw [adjusted_mul U S hs' hE',def_mul U hs' hE',gap,zero_mul,sub_zero]
  exact sub_le_sub_left (riesz_subset hd hU hS hsub hs' hE') _

theorem weyl_one (m : ℕ) :
    weylConst 1 m = weylConst 0 m / (1 + (m : ℝ) / 2) := by
  unfold weylConst
  rw [add_zero,Real.Gamma_add_one (show (1 : ℝ) ≠ 0 by norm_num),
    show 1 + 1 + (m : ℝ) / 2 = 1 + (m : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one (by positivity : 1 + (m : ℝ) / 2 ≠ 0)]
  rw [one_mul, div_div]
  congr 1
  ring

theorem coeff_one (hd : 2 ≤ d) : 3 * surfaceCoeff d 1 ≤ 4 * surfaceCoeff d 0 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hw := weylConst_pos (σ := 0) le_rfl d
  have hw' := weylConst_pos (σ := 0) le_rfl (d - 1)
  have hpos : 0 < 1 + ((d : ℝ) - 1) / 2 := by linarith
  unfold surfaceCoeff
  rw [weyl_one,weyl_one,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  field_simp
  rw [div_le_iff₀ (by linarith : 0 < 2 + ((d : ℝ) - 1))]
  linarith

theorem deficit_freq (U : Set (Euc d)) (σ : ℝ) (hE : 0 < E) :
    deficit U σ E = freq U σ (Real.sqrt E) := by
  unfold freq deficit
  rw [Real.sq_sqrt hE.le, ← Real.rpow_div_two_eq_sqrt _ hE.le,
    show ((d : ℝ) + 2 * σ) / 2 = d / 2 + σ by ring]

theorem deficit_count (signed : SignedBound) (heat : HeatComparison)
    (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hE : 0 < E) :
    deficit S 0 E ≤ 32 * deficit S 1 E := by
  have hd' : 1 ≤ d := by omega
  have hk := Real.sqrt_pos.mpr hE
  rw [deficit_freq S _ hE,deficit_freq S _ hE]
  apply (signed hd' hS hk (σ := 0) le_rfl).2.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (heat hd' hS hk (σ := 1) le_rfl).1
  apply loss_mono S (timeScale_pos hd' le_rfl hk).le
  unfold timeScale
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)


theorem count_upper (signed : SignedBound) (heat : HeatComparison)
    (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hsub : U ⊆ S)
    (hM : 0 < sizeAtOne U) (hE : 0 < E) (happ : Approx U S (1 / 2) 1 E) :
    remainder U S (64 * sizeAtOne U / 4) E ≤ 0 := by
  have h1 := (adjusted_le hS hsub 0 E).trans (deficit_count signed heat hd hS hE)
  have h2 := happ.2
  have h3 := mul_le_mul_of_nonneg_right (coeff_one hd)
    (mul_pos hM (Real.rpow_pos_of_pos hE (-(1 : ℝ) / 2))).le
  have h : adjusted U S 0 E ≤ 64 * mainTerm U 0 E := by
    unfold mainTerm at h2 ⊢
    linarith only [h1,h2,h3]
  have h' := mul_le_mul_of_nonneg_right h (denom_pos d le_rfl hE).le
  rw [adjusted_mul U S le_rfl hE,mul_assoc,term_denom hd U le_rfl hE] at h'
  simp only [gap,remainder,law,count,denom,riesz,ite_true,add_zero] at h' ⊢
  linarith only [h']

theorem comparison_one (heat : HeatComparison) (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hE : 0 < E) :
    0 ≤ deficit S 1 E ∧ deficit S 1 E ≤ (1 + 6 / E) * deficit S 1 1 := by
  have hd' : 1 ≤ d := by omega
  have hk := Real.sqrt_pos.mpr hE
  have h0 := timeScale_pos (σ := 1) hd' zero_le_one one_pos
  have h1 := heat hd' hS hk (σ := 1) le_rfl
  have h2 := heat hd' hS one_pos (σ := 1) le_rfl
  rw [deficit_freq S 1 hE,deficit_freq S 1 one_pos,Real.sqrt_one]
  refine ⟨(loss_nonneg S (timeScale_pos hd' zero_le_one hk).le).trans h1.1,?_⟩
  apply (h1.2.1 _ h0).trans
  rw [show 6 * timeScale d 1 (Real.sqrt E) / timeScale d 1 1 = 6 / E by
    unfold timeScale
    rw [Real.sq_sqrt hE.le]
    field_simp]
  exact mul_le_mul_of_nonneg_left h2.1 (by positivity)


theorem curve_near (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hsub : U ⊆ S) (hM : 0 < sizeAtOne U) (ht : 0 < t)
    (happ : Approx U S η 1 (atRank d t)) :
    |curve U S t - profile d t| ≤ η * profile d t := by
  have he : 0 < atRank d t := Real.rpow_pos_of_pos ht _
  have hd' := denom_pos d zero_le_one he
  have h1 := mul_le_mul_of_nonneg_right happ.1 hd'.le
  have h2 := mul_le_mul_of_nonneg_right
    ((adjusted_le hS hsub _ _).trans happ.2) hd'.le
  have hterm : mainTerm U 1 (atRank d t) * denom d 1 (atRank d t) =
      normalizer U * profile d t := by
    rw [term_denom hd U zero_le_one he,denom,lower_power hd ht.le]
    unfold normalizer
    ring
  rw [adjusted_mul U S zero_le_one he,mul_assoc,hterm] at h1 h2
  unfold curve
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (norm_pos hM),
    div_le_iff₀ (norm_pos hM)]
  constructor <;> linarith only [h1,h2]

theorem curve_formula (hd : 2 ≤ d) (S : Set (Euc d)) (hM : 0 < sizeAtOne U)
    (ht : 0 < t) :
    curve U S t * mainTerm U 1 1 =
      adjusted U S 1 (atRank d t) * t * atRank d t := by
  have hE : 0 < atRank d t := Real.rpow_pos_of_pos ht _
  have hn : mainTerm U 1 1 * weylConst 1 d = normalizer U := by
    simpa [denom,normalizer] using term_denom hd U zero_le_one one_pos
  have hden : denom d 1 (atRank d t) = weylConst 1 d * (t * atRank d t) := by
    rw [denom,Real.rpow_add hE,Real.rpow_one,inverse_atRank hd ht.le]
  have h := adjusted_mul U S zero_le_one hE
  rw [hden] at h
  have hnorm : 0 < normalizer U := norm_pos hM
  apply mul_right_cancel₀ hnorm.ne'
  unfold curve
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hnorm.ne',← h,← hn]
  ring


theorem curve_small (heat : HeatComparison) (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hsub : U ⊆ S) (hM : 0 < sizeAtOne U) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (happ : Approx U S (1 / 2) 1 1) : |curve U S t - profile d t| ≤ 12 * t := by
  rcases ht.eq_or_lt with rfl|ht0
  · simp [curve,profile,atRank,gap_zero,Real.zero_rpow (by positivity : (2 : ℝ) / d ≠ 0),
      Real.zero_rpow (by positivity : 1 + (d : ℝ)⁻¹ ≠ 0)]
  let E := atRank d t
  have he : 0 < E := Real.rpow_pos_of_pos ht0 _
  have he' : E ≤ 1 := by simpa [E,atRank] using atRank_mono d ht0.le ht'
  have hm := term_pos hM zero_le_one one_pos
  have hc := comparison_one heat hd hS he
  have hlo : -mainTerm U 1 1 ≤ adjusted U S 1 E := by
    obtain ⟨h1,h2⟩ := happ
    unfold adjusted at h1 ⊢
    linarith only [h1,h2,hc.1]
  have hhi := ((adjusted_le hS hsub 1 E).trans hc.2).trans
    (mul_le_mul_of_nonneg_left happ.2 (by positivity))
  have hhi' := mul_le_mul_of_nonneg_right hhi he.le
  rw [show (1 + 6 / E) * ((1 + 1 / 2) * mainTerm U 1 1) * E =
    (E + 6) * (3 / 2) * mainTerm U 1 1 by field_simp; ring] at hhi'
  have hphi : profile d t ≤ t := by
    unfold profile
    simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht'
      (show 1 ≤ 1 + 1 / (d : ℝ) by apply le_add_of_nonneg_right; positivity)
  have hphi' : 0 < profile d t := Real.rpow_pos_of_pos ht0 _
  have helo : -mainTerm U 1 1 ≤ adjusted U S 1 E * E := by
    nlinarith only [mul_le_mul_of_nonneg_right hlo he.le,
      mul_le_mul_of_nonneg_right he' hm.le]
  have hehi : adjusted U S 1 E * E ≤ 11 * mainTerm U 1 1 := by
    nlinarith only [hhi',mul_le_mul_of_nonneg_right he' hm.le,hm]
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  have hf : curve U S t * mainTerm U 1 1 = adjusted U S 1 E * t * E :=
    curve_formula hd S hM ht0
  constructor <;> apply le_of_mul_le_mul_right _ hm
  · linarith only [hf,mul_le_mul_of_nonneg_right hphi hm.le,
      mul_le_mul_of_nonneg_right helo ht0.le,mul_pos ht0 hm]
  linarith only [hf,mul_pos hphi' hm,mul_le_mul_of_nonneg_right hehi ht0.le,mul_pos ht0 hm]


variable {V W : ℕ → Set (Euc d)}

def Approximates (V W : ℕ → Set (Euc d)) :=
  ∀ a B δ η : ℝ, 0 < a → a ≤ B → 0 < δ → 0 < η →
    ∀ᶠ i in atTop, ∀ E ∈ Set.Icc a B, ∀ σ ∈ Set.Icc δ 1, Approx (V i) (W i) η σ E

theorem uniform_curve (heat : HeatComparison) (hd : 2 ≤ d)
    (hS : ∀ i, IsFiniteVolOpen (W i) ∧ V i ⊆ W i)
    (hM : Tendsto (fun i => sizeAtOne (V i)) atTop atTop)
    (happ : Approximates V W) (hb : 1 < b) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 b, |curve (V i) (W i) t - profile d t| ≤ r := by
  let a := min 1 (r / 12)
  have ha : 0 < a := lt_min one_pos (by positivity)
  have hab := (min_le_left (1 : ℝ) (r / 12)).trans hb.le
  have hb' : 0 < b := by linarith
  have hp : 0 < profile d b := Real.rpow_pos_of_pos hb' _
  have hE : 0 < atRank d a := Real.rpow_pos_of_pos ha _
  filter_upwards [hM.eventually (eventually_gt_atTop 0),
    happ 1 1 1 (1 / 2) one_pos le_rfl one_pos (by norm_num),
    happ (atRank d a) (atRank d b) 1 (r / profile d b) hE (atRank_mono d ha.le hab)
      one_pos (by positivity)] with i hMi hlow hhigh
  intro t ht
  rcases le_total t a with h|h
  · apply (curve_small heat hd (hS i).1 (hS i).2 hMi ht.1 (h.trans (min_le_left _ _))
      (hlow 1 ⟨le_rfl,le_rfl⟩ 1 ⟨le_rfl,le_rfl⟩)).trans
    linarith only [h.trans (min_le_right _ _)]
  have h' := hhigh (atRank d t) ⟨atRank_mono d ha.le h,atRank_mono d ht.1 ht.2⟩
    1 ⟨le_rfl,le_rfl⟩
  apply (curve_near hd (hS i).1 (hS i).2 hMi (ha.trans_le h) h').trans
  exact (mul_le_mul_of_nonneg_left (profile_mono d ht.1 ht.2)
    (div_pos hr hp).le).trans_eq (div_mul_cancel₀ _ hp.ne')

end LocalRanks


end Drum
end
