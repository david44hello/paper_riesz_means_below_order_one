-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-! Rank identities, scaling and the reduction of A7.2 to A7.1. -/
namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}

theorem base_pos (hU : IsFiniteVolOpen U) : 0 < baseRank U :=
  mul_pos (weylConst_pos le_rfl d) hU.vol_pos

theorem coeff_pos {σ : ℝ} (hσ : 0 ≤ σ) : 0 < surfaceCoeff d σ :=
  div_pos (weylConst_pos hσ _) (mul_pos (by norm_num) (weylConst_pos hσ _))

theorem pred_pos (hU : IsFiniteVolOpen U) (hx : 0 < x) : 0 < predict U x :=
  Real.rpow_pos_of_pos (div_pos hx (base_pos hU)) _

theorem pred_strict (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : predict U x < predict U y :=
  Real.rpow_lt_rpow (div_nonneg hx (base_pos hU).le)
    (div_lt_div_of_pos_right hxy (base_pos hU)) (by positivity)

theorem pred_rank (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 0 < x) :
    baseRank U * predict U x ^ ((d : ℝ) / 2) = x := by
  have hd' : (0 : ℝ) < d := by positivity
  change baseRank U * ((x / baseRank U) ^ ((2 : ℝ) / d)) ^ ((d : ℝ) / 2) = x
  rw [← Real.rpow_mul (div_pos hx (base_pos hU)).le,
      show (2 : ℝ) / d * (d / 2 : ℝ) = 1 by field_simp, Real.rpow_one]
  exact mul_div_cancel₀ x (base_pos hU).ne'


theorem dilate_open (hU : IsFiniteVolOpen U) (hk : 0 < k) :
    IsFiniteVolOpen (dilateSet k U) := by
  have h : 0 < vol (dilateSet k U) := by
    rw [vol_dilateSet hk]
    exact mul_pos (pow_pos hk _) hU.vol_pos
  exact ⟨hU.1.preimage (show Continuous (fun x : Euc d => k⁻¹ • x) by fun_prop), ENNReal.toReal_pos_iff.mp h⟩

theorem gap_dilate (hk : 0 < k) (U : Set (Euc d)) (r : ℝ) (z : Euc d) :
    shiftGap (dilateSet k U) (r • z) = k ^ d * shiftGap U ((r / k) • z) := by
  unfold shiftGap
  rw [← vol_dilateSet hk]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, translateSet, dilateSet, Set.mem_ofPred_eq,
    smul_sub, smul_smul, div_eq_inv_mul]

theorem trans_dilate (hk : 0 < k) (U : Set (Euc d)) (r : ℝ) :
    translation (dilateSet k U) r = k ^ d / k * translation U (r / k) := by
  unfold translation
  simp only [gap_dilate hk, integral_const_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [hk.ne']

theorem pred_dilate (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k)
    (hx : 0 < x) : predict (dilateSet k U) x = predict U x / k ^ 2 := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold predict
  rw [vol_dilateSet hk, mul_comm (k ^ d), ← mul_assoc,
    ← div_div, Real.div_rpow
    (div_pos hx (mul_pos (weylConst_pos le_rfl d) hU.vol_pos)).le (pow_pos hk d).le]
  congr 1
  rw [← Real.rpow_natCast_mul hk.le,
    show (d : ℝ) * ((2 : ℝ) / d) = 2 by field_simp, Real.rpow_two]

theorem ratio_dilate (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k)
    (hx : 0 < x) :
    correctionRatio (dilateSet k U) x =
    surfaceCoeff d 0 * translation U (1 / k) / (vol U * Real.sqrt (predict U x)) := by
  unfold correctionRatio sizeAtOne
  rw [trans_dilate hk, vol_dilateSet hk, pred_dilate hd hU hk hx,
    Real.sqrt_div (pred_pos hU hx).le, Real.sqrt_sq hk.le]
  have hv := hU.vol_pos
  have he := Real.sqrt_pos.mpr (pred_pos hU hx)
  field_simp

theorem shift_eq (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hx : 0 < x) (M : ℝ) :
    x * (surfaceCoeff d 0 * M / (vol U * Real.sqrt (predict U x))) =
      boundaryShift U M x := by
  have he := pred_pos hU hx
  have hv := hU.vol_pos
  have hw := weylConst_pos (σ := 0) le_rfl d
  unfold boundaryShift surfaceCoeff
  rw [show ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 - 1 / 2 by ring,
    Real.rpow_sub he, ← Real.sqrt_eq_rpow]
  have h := pred_rank hd hU hx
  unfold baseRank at h
  have hs := Real.sqrt_pos.mpr he
  field_simp
  linear_combination -weylConst 0 (d - 1) * M * h


/-- The two BV inputs to the fixed-domain reduction. -/
def BVTranslation : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → variation U < ⊤ →
    Tendsto (translation U) (𝓝[>] 0) (𝓝 (variation U).toReal)

def BVPositive : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → variation U < ⊤ →
    0 < (variation U).toReal

theorem dilate_flat {k : ℕ → ℝ} {P : ℝ}
    (hlim : Tendsto (translation U) (𝓝[>] 0) (𝓝 P)) (hP : 0 < P)
    (hk : ∀ i, 0 < k i) (ht : Tendsto k atTop atTop) :
    Flat (fun i => dilateSet (k i) U) := by
  have hl : ∀ r : ℝ, 0 < r → Tendsto (fun i => translation U (r / k i)) atTop (𝓝 P) := by
    intro r hr
    apply hlim.comp (f := fun i => r / k i)
    exact tendsto_inf.mpr ⟨ht.const_div_atTop r,
      tendsto_principal.mpr (Eventually.of_forall (fun i => div_pos hr (hk i)))⟩
  intro r hr
  have hh := (hl r hr).div (hl 1 one_pos) hP.ne'
  rw [div_self hP.ne'] at hh
  apply hh.congr'
  filter_upwards with i
  simp only [sizeAtOne, trans_dilate (hk i)]
  exact (mul_div_mul_left _ _ (div_pos (pow_pos (hk i) d) (hk i)).ne').symm

theorem descend_rank (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k)
    {ε : ℝ} (he : ε < 1 / 2)
    (hM : (1 - ε) * (variation U).toReal ≤ (1 - ε / 2) * translation U (1 / k))
    {j : ℕ} (hj : (0 : ℝ) < j) (hg : LocalGain (dilateSet k U) (ε / 2) j) :
    predict U (j + (1 - ε) * boundaryShift U (variation U).toReal j) < dirichletEig U j := by
  let t := (j : ℝ) + (1 - ε) * boundaryShift U (variation U).toReal j
  have hw := weylConst_pos (σ := 0) le_rfl (d - 1)
  have hp := pred_pos hU hj
  have ht : 0 < t := by
    have : 0 < 1 - ε := by linarith
    unfold t boundaryShift
    positivity
  have hs : t ≤ j * (1 + (1 - ε / 2) * correctionRatio (dilateSet k U) j) := by
    rw [ratio_dilate hd hU hk hj, mul_add, mul_one, mul_left_comm (j : ℝ),
      shift_eq hd hU hj]
    apply add_le_add_right
    unfold boundaryShift
    have h := mul_le_mul_of_nonneg_right hM
      (show 0 ≤ weylConst 0 (d - 1) * predict U j ^ (((d : ℝ) - 1) / 2) / 4 by positivity)
    linarith only [h]
  have hg' := hg.2.1
  change predict U t < dirichletEig U j
  rw [pred_dilate hd hU hk (ht.trans_le hs), dirichletEig, dirichletEig0_dilateSet hk,
    show k ^ (-2 : ℤ) = (k ^ 2)⁻¹ by norm_num] at hg'
  rw [div_eq_inv_mul, mul_lt_mul_iff_right₀ (by positivity : 0 < (k ^ 2)⁻¹)] at hg'
  exact lt_of_le_of_lt (Real.rpow_le_rpow (div_nonneg ht.le (base_pos hU).le)
    (div_le_div_of_nonneg_right hs (base_pos hU).le) (by positivity)) hg'


theorem descend_blocks (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k)
    {b ε N : ℝ} (he : ε < 1 / 2)
    (hM : (1 - ε) * (variation U).toReal ≤ (1 - ε / 2) * translation U (1 / k))
    (hN : baseRank (dilateSet k U) = N)
    (hb : LocalBlocks (dilateSet k U) b (ε / 2)) : Ranks U b ε N := by
  have hpos : 0 < N := hN ▸ base_pos (dilate_open hU hk)
  unfold LocalBlocks at hb
  rw [hN] at hb
  obtain ⟨s, hgood, _, hcard⟩ := hb
  refine ⟨s.biUnion id, ?_, ?_⟩
  · linarith only [hcard]
  intro j hj
  obtain ⟨t, ht, hjt⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨l, u, _, rfl, hl, hu, _, hg⟩ := hgood t ht
  obtain ⟨hlj, hju⟩ := Finset.mem_Icc.mp hjt
  have hjN := hl.trans (Nat.cast_le.mpr hlj)
  exact ⟨hjN, (Nat.cast_le.mpr hju).trans hu, descend_rank hd hU hk he hM
    (hpos.trans_le hjN) (hg j hjt)⟩

/-- A countersequence of arbitrary real window starts can be normalized
to have precisely the correct base ranks at every index. -/
theorem scales (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (N : ℕ → ℝ)
    (hN : ∀ i, 0 < N i) (ht : Tendsto N atTop atTop) :
    ∃ k : ℕ → ℝ, (∀ i, 0 < k i) ∧ Tendsto k atTop atTop ∧
      ∀ i, baseRank (dilateSet (k i) U) = N i := by
  have hd' : (0 : ℝ) < d := by positivity
  have hv := base_pos hU
  let k := fun i => (N i / baseRank U) ^ (1 / (d : ℝ))
  have hk : ∀ i, 0 < k i := fun i => Real.rpow_pos_of_pos (div_pos (hN i) hv) _
  refine ⟨k, hk, (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d)).comp
    (ht.atTop_div_const hv), ?_⟩
  intro i
  have hkd : k i ^ d = N i / baseRank U := by
    unfold k
    rw [← Real.rpow_mul_natCast (div_pos (hN i) hv).le, div_mul_cancel₀ _ hd'.ne',
      Real.rpow_one]
  change weylConst 0 d * vol (dilateSet (k i) U) = _
  rw [vol_dilateSet (hk i), hkd, mul_left_comm]
  exact div_mul_cancel₀ _ hv.ne'

end LocalRanks

open LocalRanks in
/-- A7.2 from A7.1 and the two independent BV inputs. -/
theorem fixedRanks_proof (moving : MovingRanks) (bv : BVTranslation)
    (pos : BVPositive) : FixedRanks := by
  intro d hd U hU hfin b ε hb hε he
  have hp := pos hd hU hfin
  have hlim := bv hd hU hfin
  by_contra h
  choose N hN hbad using (fun i : ℕ =>
    frequently_atTop.mp (not_eventually.mp h) (i + 1))
  have hpos : ∀ i, 0 < N i := fun i => lt_of_lt_of_le (by positivity) (hN i)
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (hN i))
      tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hkt, hbase⟩ := scales hd hU N hpos ht
  have flat := dilate_flat hlim hp hk hkt
  have hblocks := moving hd (fun i => dilate_open hU (hk i)) flat hb
    (half_pos hε) (by linarith)
  have ht' : Tendsto (fun i => 1 / k i) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inf.mpr ⟨hkt.const_div_atTop 1,
      tendsto_principal.mpr (Eventually.of_forall (fun i => one_div_pos.mpr (hk i)))⟩
  have hm := ((hlim.comp ht').const_mul (1 - ε / 2)).eventually
    (lt_mem_nhds (show (1 - ε) * (variation U).toReal <
      (1 - ε / 2) * (variation U).toReal by nlinarith))
  obtain ⟨i, hbi, hmi⟩ := (hblocks.and hm).exists
  exact hbad i (descend_blocks hd hU (hk i) he (le_of_lt hmi) (hbase i) hbi)

end Drum
end
