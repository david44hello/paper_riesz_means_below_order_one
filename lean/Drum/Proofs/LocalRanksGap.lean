-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksWeights

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}


variable {σ E F c ε b : ℝ} {S : Set (Euc d)}

def law (m : ℕ) (v x : ℝ) := weylConst 0 m * v * x ^ ((m : ℝ) / 2)

def remainder (U S : Set (Euc d)) (c x : ℝ) :=
  law d (vol U) x - count S x - law (d - 1) c x

def gap (U S : Set (Euc d)) (c σ x : ℝ) :=
  vol U * denom d σ x - riesz S σ x - c * denom (d - 1) σ x

theorem law_cont (m : ℕ) (v : ℝ) : Continuous (law m v) :=
  continuous_const.mul (Real.continuous_rpow_const (by positivity))

theorem rem_meas (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ) :
    Measurable (remainder U S c) :=
  ((law_cont d (vol U)).measurable.sub (count_meas hd hS)).sub
    (law_cont (d - 1) c).measurable

theorem rem_int (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ)
    (hσ : 0 < σ) (hE : 0 < E) :
    IntegrableOn (fun u => weight σ E u * remainder U S c u) (Set.Ioo 0 E) := by
  simp only [remainder,law,mul_sub]
  exact ((model_int hσ hE d _).sub (count_int hd hS hσ hE)).sub (model_int hσ hE _ _)

theorem rem_identity (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ)
    (hσ : 0 < σ) (hE : 0 < E) :
    (∫ u in Set.Ioo 0 E, weight σ E u * remainder U S c u) = gap U S c σ E := by
  simp only [remainder,law,mul_sub]
  have h1 : Integrable (fun u => weight σ E u * (weylConst 0 d * vol U * u ^ ((d : ℝ) / 2)) -
      weight σ E u * count S u) (volume.restrict (Set.Ioo 0 E)) :=
    (model_int hσ hE d (weylConst 0 d * vol U)).sub (count_int hd hS hσ hE)
  rw [integral_sub h1
    (model_int hσ hE (d - 1) (weylConst 0 (d - 1) * c)), integral_sub (model_int hσ hE d _) (count_int hd hS hσ hE),
    model_identity (by omega : 1 ≤ d) hσ hE, model_identity (by omega : 1 ≤ d - 1) hσ hE,
    count_identity hd hS hσ hE]
  rfl

theorem gap_zero (U S : Set (Euc d)) (c : ℝ) : gap U S c 1 0 = 0 := by
  have h : riesz S 1 0 = 0 := by
    simp only [riesz,one_ne_zero,ite_false,rieszMean]
    split
    · rfl
    rw [tsum_eq_sum (s := ∅),Finset.sum_empty]
    intro j _
    rw [max_eq_right (sub_nonpos.mpr (dirichletEig0_nonneg S j)), Real.rpow_one]
  unfold gap denom
  rw [h,Real.zero_rpow (by positivity : (d : ℝ) / 2 + 1 ≠ 0),
    Real.zero_rpow (by positivity : ((d - 1 : ℕ) : ℝ) / 2 + 1 ≠ 0)]
  ring

theorem rem_one (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ)
    (hE : 0 < E) : IntervalIntegrable (remainder U S c) volume 0 E := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le]
  simpa [weight] using rem_int hd hS U c one_pos hE

theorem primitive (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ)
    (hE : 0 ≤ E) : (∫ u in (0 : ℝ)..E, remainder U S c u) = gap U S c 1 E := by
  rcases hE.eq_or_lt with rfl|h
  · rw [intervalIntegral.integral_same,gap_zero]
  rw [intervalIntegral.integral_of_le h.le,integral_Ioc_eq_integral_Ioo]
  simpa [weight] using rem_identity hd hS U c one_pos h

theorem gap_increment (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ)
    (hE : 0 ≤ E) (hF : 0 < F) :
    (∫ u in E..F, remainder U S c u) = gap U S c 1 F - gap U S c 1 E := by
  have h0 : IntervalIntegrable (remainder U S c) volume 0 E := by
    rcases hE.eq_or_lt with rfl|h
    · simp
    exact rem_one hd hS U c h
  have h := intervalIntegral.integral_add_adjacent_intervals h0
    (h0.symm.trans (rem_one hd hS U c hF))
  rw [primitive hd hS U c hE,primitive hd hS U c hF.le] at h
  linarith

theorem positive_order_at_record (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hE : 0 < E) (hσ : 0 < σ) (hs : σ ≤ 1)
    (hr : ∀ u ∈ Set.Icc 0 E, gap U S c 1 u ≤ gap U S c 1 E) :
    0 ≤ gap U S c σ E := by
  rw [← rem_identity hd hS U c hσ hE]
  apply weight_tails (rem_meas hd hS U c) (weight_measurable σ E) (weight_nonneg hσ E)
    (weight_mono hσ hs E) (rem_int hd hS U c hσ hE)
  intro u hu
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2,
    gap_increment hd hS U c hu.1 hE]
  exact sub_nonneg.mpr (hr u hu)


theorem gap_cont (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d)) (c : ℝ)
    (hE : 0 < E) : ContinuousOn (gap U S c 1) (Set.Icc 0 E) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (rem_one hd hS U c hE)
    (Set.Icc_subset_uIcc (show (0 : ℝ) ∈ Set.Icc 0 E from ⟨le_rfl,hE.le⟩))
  rw [Set.uIcc_of_le hE.le] at h
  exact h.congr (fun _ hx => (primitive hd hS U c hx.1).symm)

/-- Using a rise on the right gives the *closed* count at the crossing. -/
theorem zero_order_at_crossing (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (hE : 0 < E)
    (hr : ∀ x, E < x → ∃ y ∈ Set.Ioc E x, gap U S c 1 E < gap U S c 1 y) :
    0 ≤ gap U S c 0 E := by
  let g := fun y => law d (vol U) y - count S E - law (d - 1) c y
  have hg : Continuous g := ((law_cont _ _).sub continuous_const).sub (law_cont _ _)
  have hge : gap U S c 0 E = g E := by
    simp only [gap,denom,riesz,ite_true,add_zero,g,law,count]
    ring
  rw [hge]
  by_contra! hbad
  obtain ⟨r,hr',hneg⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt.preimage_mem_nhds
    (gt_mem_nhds hbad))
  obtain ⟨y,hy,hgap⟩ := hr (E + r / 2) (by linarith)
  have hy' := hE.trans hy.1
  have hi := (rem_one hd hS U c hE).symm.trans (rem_one hd hS U c hy')
  have h : ∀ x ∈ Set.Icc E y, remainder U S c x ≤ 0 := by
    intro x hx
    have hdist : x ∈ Metric.ball E r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hy.2,hx.2]
    have h1 : g x < 0 := hneg hdist
    have h2 : count S E ≤ count S x := Nat.cast_le.mpr (count_mono hd hS hx.1)
    unfold remainder
    unfold g at h1
    linarith
  have h3 := intervalIntegral.integral_mono_on hy.1.le hi
    (intervalIntegrable_const (c := (0 : ℝ))) h
  rw [gap_increment hd hS U c hE.le hy',intervalIntegral.integral_const,smul_zero] at h3
  linarith

theorem riesz_subset (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hS : IsFiniteVolOpen S)
    (hsub : U ⊆ S) (hσ : 0 ≤ σ) (hE : 0 < E) : riesz U σ E ≤ riesz S σ E := by
  rcases hσ.eq_or_lt with rfl|hs
  · simpa [riesz] using count_domain hd hU hS hsub E
  rw [← count_identity hd hU hs hE,← count_identity hd hS hs hE]
  exact integral_mono (count_int hd hU hs hE) (count_int hd hS hs hE) fun x =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_domain hd hU hS hsub x))
      (weight_nonneg hs E x)

theorem deficit_of_gap (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hS : IsFiniteVolOpen S)
    (hsub : U ⊆ S) (hσ : 0 ≤ σ) (hE : 0 < E)
    (h : 0 ≤ gap U S (c * sizeAtOne U / 4) σ E) :
    c * mainTerm U σ E ≤ deficit U σ E := by
  apply le_of_mul_le_mul_right _ (denom_pos d hσ hE)
  rw [mul_assoc, term_mul U hσ hE, def_mul U hσ hE]
  unfold gap denom at h
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
  unfold denom
  linarith only [h,riesz_subset hd hU hS hsub hσ hE]


def atRank (d : ℕ) (t : ℝ) := t ^ ((2 : ℝ) / d)

theorem atRank_mono (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    atRank d s ≤ atRank d t := Real.rpow_le_rpow hs hst (by positivity)

theorem predict_scaled (hU : IsFiniteVolOpen U) (t : ℝ) :
    predict U (t * baseRank U) = atRank d t := by
  unfold predict
  rw [show weylConst 0 d * vol U = baseRank U from rfl,mul_div_cancel_right₀ _ (base_pos hU).ne']
  rfl

theorem atRank_inverse (hd : 2 ≤ d) (hE : 0 ≤ E) :
    atRank d (E ^ ((d : ℝ) / 2)) = E := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold atRank
  rw [← Real.rpow_mul hE, show (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 by field_simp,Real.rpow_one]

theorem inverse_atRank (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    atRank d t ^ ((d : ℝ) / 2) = t := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold atRank
  rw [← Real.rpow_mul ht, show (2 : ℝ) / d * (d / 2 : ℝ) = 1 by field_simp,Real.rpow_one]

theorem lower_power (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    atRank d t ^ (((d - 1 : ℕ) : ℝ) / 2 + 1) = profile d t := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold atRank profile
  rw [← Real.rpow_mul ht, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  congr 1
  field_simp
  ring

def normalizer (U : Set (Euc d)) := sizeAtOne U / 4 * weylConst 1 (d - 1)

def curve (U S : Set (Euc d)) (t : ℝ) := gap U S 0 1 (atRank d t) / normalizer U

theorem norm_pos (hM : 0 < sizeAtOne U) : 0 < normalizer U :=
  mul_pos (div_pos hM (by norm_num)) (weylConst_pos zero_le_one _)

theorem curve_shift (hd : 2 ≤ d) (hM : 0 < sizeAtOne U) {t : ℝ} (ht : 0 ≤ t)
    (S : Set (Euc d)) (C : ℝ) :
    curve U S t - C * profile d t =
      gap U S (C * sizeAtOne U / 4) 1 (atRank d t) / normalizer U := by
  have hn := norm_pos hM
  unfold curve gap
  rw [show denom (d - 1) 1 (atRank d t) = weylConst 1 (d - 1) * profile d t by
    unfold denom; rw [lower_power hd ht]]
  field_simp
  unfold normalizer
  ring


theorem gap_of_rising (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hM : 0 < sizeAtOne U) {t C : ℝ} (ht : 0 < t)
    (hr : Rising (fun s => curve U S s - C * profile d s) b t)
    (hσ : 0 ≤ σ) (hs : σ ≤ 1) :
    0 ≤ gap U S (C * sizeAtOne U / 4) σ (atRank d t) := by
  have hd' : (0 : ℝ) < d := by positivity
  have he : 0 < atRank d t := Real.rpow_pos_of_pos ht _
  have hn := norm_pos hM
  rcases hσ.eq_or_lt with rfl|hσ'
  · apply zero_order_at_crossing hd hS he
    intro x hx
    have hx' := Real.rpow_lt_rpow he.le hx (by positivity : (0 : ℝ) < d / 2)
    rw [inverse_atRank hd ht.le] at hx'
    obtain ⟨u,hu,hgt⟩ := hr.2 _ hx'
    have hu' := ht.trans hu.1
    have hub := atRank_mono d hu'.le (hu.2.trans (min_le_right _ _))
    rw [atRank_inverse hd (he.trans hx).le] at hub
    refine ⟨atRank d u,⟨Real.rpow_lt_rpow ht.le hu.1 (by positivity),hub⟩,?_⟩
    dsimp only at hgt
    rw [curve_shift hd hM ht.le,curve_shift hd hM hu'.le] at hgt
    exact (div_lt_div_iff_of_pos_right hn).mp hgt
  apply positive_order_at_record hd hS he hσ' hs
  intro u hu
  have hu' := Real.rpow_le_rpow hu.1 hu.2 (by positivity : (0 : ℝ) ≤ d / 2)
  rw [inverse_atRank hd ht.le] at hu'
  have hp := Real.rpow_nonneg hu.1 ((d : ℝ) / 2)
  have hle := hr.1 _ ⟨hp,hu'⟩
  dsimp only at hle
  rw [curve_shift hd hM hp, curve_shift hd hM ht.le,atRank_inverse hd hu.1] at hle
  exact (div_le_div_iff_of_pos_right hn).mp hle

theorem estimate_of_rising (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hS : IsFiniteVolOpen S) (hsub : U ⊆ S) (hM : 0 < sizeAtOne U)
    (hε : 0 < ε) (he : ε < 1 / 2) {t : ℝ} (ht : 0 < t)
    (hr : Rising (fun s => curve U S s - (1 - ε / 8) * profile d s) b t) :
    RecordEstimate U ε (ε / 8) (t * baseRank U) := by
  intro σ hσ hs
  rw [predict_scaled hU]
  have hp : 0 < atRank d t := Real.rpow_pos_of_pos ht _
  have hg := gap_of_rising hd hS hM ht hr hσ (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 - ε / 6 ≤ 1 - ε / 8)
    (term_pos hM hσ hp).le) (deficit_of_gap hd hU hS hsub hσ hp hg)


theorem curve_cont (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (U : Set (Euc d))
    (hb : 0 < b) : ContinuousOn (curve U S) (Set.Icc 0 b) := by
  have hc : Continuous (atRank d) := Real.continuous_rpow_const (by positivity)
  have hb' : 0 < atRank d b := Real.rpow_pos_of_pos hb _
  have hsub : Set.MapsTo (atRank d) (Set.Icc 0 b) (Set.Icc 0 (atRank d b)) :=
    fun _ hx => ⟨Real.rpow_nonneg hx.1 _,atRank_mono d hx.1 hx.2⟩
  exact ((gap_cont hd hS U 0 hb').comp hc.continuousOn hsub).div_const _

theorem curve_upper (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hM : 0 < sizeAtOne U)
    (hcnt : ∀ x ∈ Set.Icc 1 (atRank d b), remainder U S (64 * sizeAtOne U / 4) x ≤ 0)
    (t : ℝ) (ht : t ∈ Set.Icc 1 b) (u : ℝ) (hu : u ∈ Set.Icc t b) :
    curve U S u - curve U S t ≤ 64 * (profile d u - profile d t) := by
  have ht0 := zero_lt_one.trans_le ht.1
  have hu0 := ht0.trans_le hu.1
  have h1 : 1 ≤ atRank d t := Real.one_le_rpow ht.1 (by positivity)
  have h2 : atRank d t ≤ atRank d u := atRank_mono d ht0.le hu.1
  have h3 : atRank d u ≤ atRank d b := atRank_mono d hu0.le hu.2
  have ht' := zero_lt_one.trans_le h1
  have hu' := ht'.trans_le h2
  let c := 64 * sizeAtOne U / 4
  have hi := (rem_one hd hS U c ht').symm.trans (rem_one hd hS U c hu')
  have h := intervalIntegral.integral_mono_on h2 hi (intervalIntegrable_const (c := (0 : ℝ)))
    (fun x hx => hcnt x ⟨h1.trans hx.1,hx.2.trans h3⟩)
  rw [gap_increment hd hS U c ht'.le hu',intervalIntegral.integral_const,smul_zero] at h
  have h4 := div_le_div_of_nonneg_right (sub_nonpos.mp h) (norm_pos hM).le
  unfold c at h4
  rw [← curve_shift hd hM hu0.le,← curve_shift hd hM ht0.le] at h4
  linarith only [h4]

def HasRecords (U : Set (Euc d)) (b ε : ℝ) :=
  ∃ B : Set ℝ, Rich B (ε * (b - 1) * baseRank U / 1280) ∧
    ∀ x ∈ B, InWindow U b x ∧ RecordEstimate U ε (ε / 8) x

theorem records (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hS : IsFiniteVolOpen S) (hsub : U ⊆ S) (hM : 0 < sizeAtOne U)
    (hb : 1 < b) (hε : 0 < ε) (he : ε < 1 / 2)
    (hcl : ∀ t ∈ Set.Icc 0 b, |curve U S t - profile d t| ≤
      ε * (b - 1) * b ^ (1 / (d : ℝ)) / 64)
    (hcnt : ∀ x ∈ Set.Icc 1 (atRank d b), remainder U S (64 * sizeAtOne U / 4) x ≤ 0) :
    HasRecords U b ε := by
  have hr := rich_scale (base_pos hU) (rich_curve hd hb hε he
    (curve_cont hd hS U (by linarith)) hcl (curve_upper hd hS hM hcnt))
  rw [div_mul_eq_mul_div] at hr
  refine ⟨_,hr,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hp : 0 < t := lt_of_lt_of_le (by unfold leftEdge; linarith) ht.1.1
  exact ⟨⟨mul_le_mul_of_nonneg_right ht.1.1 (base_pos hU).le,
    mul_le_mul_of_nonneg_right ht.1.2 (base_pos hU).le⟩,
    estimate_of_rising hd hU hS hsub hM hε he hp ht.2⟩

end LocalRanks


end Drum
end
