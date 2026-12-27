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

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k : ℝ}

/-! A2. For d ≥ 2, flat families of open sets of positive finite volume have M = o(V) and M → ∞. -/

def FlatGrowth : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (U i)) →
    Flat U → Tendsto (fun i => sizeAtOne (U i)) atTop atTop

def FlatRatio : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (U i)) →
    Flat U → Tendsto (fun i => sizeAtOne (U i) / vol (U i)) atTop (𝓝 0)

theorem size_nonnegative (U : Set (Euc d)) : 0 ≤ sizeAtOne U := by
  unfold sizeAtOne translation
  exact div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg)
    (mul_nonneg zero_le_one (integral_nonneg fun _ => abs_nonneg _))

theorem size_positive {V : ℕ → Set (Euc d)} (hf : Flat V) :
    ∀ᶠ i in atTop, 0 < sizeAtOne (V i) := by
  filter_upwards [(hf 1 one_pos).eventually (lt_mem_nhds zero_lt_one)] with i hi
  have h : 0 < sizeAtOne (V i) / sizeAtOne (V i) := hi
  exact (size_nonnegative _).lt_of_ne fun h0 => by simp [← h0] at h

def unit (d : ℕ) := Metric.ball (0 : Euc d) 1
def unitMoment (d : ℕ) := ∫ z in unit d, |if hd : 0 < d then z ⟨0, hd⟩ else 0|

theorem unit_fin (d : ℕ) : volume (unit d) ≠ ⊤ := measure_ball_lt_top.ne

theorem unit_pos (d : ℕ) : 0 < vol (unit d) :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    ⟨0,Metric.mem_ball_self one_pos⟩).ne' (unit_fin d)

theorem moment_nonneg (d : ℕ) : 0 ≤ unitMoment d := integral_nonneg fun _ => abs_nonneg _

theorem moment_pos (h : 0 < sizeAtOne U) : 0 < unitMoment d := by
  apply (moment_nonneg d).lt_of_ne
  intro hh
  change 0 < (∫ z in unit d, shiftGap U ((1 : ℝ) • z)) / (1 * unitMoment d) at h
  simp [← hh] at h

theorem gap_int (h : 0 < sizeAtOne U) : IntegrableOn (shiftGap U) (unit d) := by
  change 0 < (∫ z in unit d, shiftGap U ((1 : ℝ) • z)) / (1 * unitMoment d) at h
  simp only [one_smul,one_mul] at h
  by_contra hi
  rw [integral_undef hi,zero_div] at h
  exact lt_irrefl _ h

theorem gap_avg (h : 0 < sizeAtOne U) :
    (∫ z in unit d, shiftGap U z) = sizeAtOne U * unitMoment d := by
  have hm := moment_pos h
  change _ = ((∫ z in unit d, shiftGap U ((1 : ℝ) • z)) /
    (1 * unitMoment d)) * unitMoment d
  simp only [one_smul,one_mul,div_mul_cancel₀ _ hm.ne']

theorem trans_measure (U : Set (Euc d)) (z : Euc d) :
    volume (translateSet U z) = volume U := by
  have heq : translateSet U z = (fun x : Euc d => x + (-z)) ⁻¹' U := by
    ext x
    simp [translateSet,sub_eq_add_neg]
  rw [heq,measure_preimage_add_right]

theorem gap_le (hU : IsFiniteVolOpen U) (z : Euc d) :
    shiftGap U z ≤ 2 * vol U := by
  have h1 : volume (translateSet U z) ≠ ⊤ := by rw [trans_measure]; exact hU.2.2.ne
  have hsub : (U \ translateSet U z) ∪ (translateSet U z \ U) ⊆ U ∪ translateSet U z :=
    Set.union_subset_union Set.sdiff_subset Set.sdiff_subset
  apply (measureReal_mono hsub (measure_union_ne_top hU.2.2.ne h1)).trans
  apply (measureReal_union_le _ _).trans
  change vol U + vol (translateSet U z) ≤ _
  rw [vol_translateSet,two_mul]

theorem trans_upper (hU : IsFiniteVolOpen U) (hr : 0 < k) :
    translation U k * (k * unitMoment d) ≤ vol (unit d) * (2 * vol U) := by
  have hv : 0 < vol (unit d) := unit_pos d
  have hu := hU.vol_pos
  rcases (moment_nonneg d).eq_or_lt with h|h
  · rw [← h,mul_zero,mul_zero]
    positivity
  change ((∫ z in unit d, shiftGap U (k • z)) / (k * unitMoment d)) * _ ≤ _
  rw [div_mul_cancel₀ _ (mul_pos hr h).ne']
  have hgi : IntegrableOn (fun _ => 2 * vol U) (unit d) :=
    integrableOn_const (unit_fin d)
  have hineq := integral_mono_of_nonneg
    (f := fun z => shiftGap U (k • z)) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hgi (Eventually.of_forall fun z => gap_le hU _)
  rw [setIntegral_const,smul_eq_mul] at hineq
  exact hineq

theorem shift_steps (hU : IsFiniteVolOpen U) (n : ℕ) (z : Euc d) :
    vol (U \ translateSet U (n • z)) ≤ n * shiftGap U z := by
  induction n with
  | zero => simp [translateSet,vol]
  | succ n ih =>
    let A := U \ translateSet U z
    let B := translateSet (U \ translateSet U (n • z)) z
    have hsub : U \ translateSet U ((n + 1 : ℕ) • z) ⊆ A ∪ B := by
      rintro x ⟨hx,hx'⟩
      by_cases h : x - z ∈ U
      · exact Or.inr ⟨h,fun h' => hx' (by
          change x - ((n + 1 : ℕ) • z) ∈ U
          rw [succ_nsmul, add_comm, ← sub_sub]
          exact h')⟩
      exact Or.inl ⟨hx,h⟩
    have ha : volume A ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU.2.2)
    have hb : volume B ≠ ⊤ := by
      unfold B
      rw [trans_measure]
      exact ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU.2.2)
    have ht : volume (translateSet U z \ U) ≠ ⊤ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      rw [trans_measure]
      exact hU.2.2
    have hgap : vol A ≤ shiftGap U z :=
      measureReal_mono Set.subset_union_left (measure_union_ne_top ha ht)
    apply (measureReal_mono hsub (measure_union_ne_top ha hb)).trans
    apply (measureReal_union_le _ _).trans
    change vol A + vol B ≤ _
    unfold B
    rw [vol_translateSet,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ih hgap

theorem flatRatio_proof : FlatRatio := by
  intro d hd U hU hf
  have hs := size_positive hf
  obtain ⟨j,hj⟩ := hs.exists
  have hm := moment_pos hj
  have hb := unit_pos d
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun i =>
      ha.trans_le (div_nonneg (size_nonnegative _) (hU i).vol_pos.le)
  intro a ha
  let r := 8 * vol (unit d) / (a * unitMoment d)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hs, (hf r hr).eventually
    (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with i hi h
  have h0 := (lt_div_iff₀ hi).mp h
  have h1 := mul_lt_mul_of_pos_right h0 (mul_pos hr hm)
  have h2 := h1.trans_le (trans_upper (hU i) hr)
  rw [show r * unitMoment d = 8 * vol (unit d) / a by unfold r; field_simp] at h2
  have hv := (hU i).vol_pos
  field_simp at h2
  exact (div_lt_iff₀ hv).mpr (by nlinarith)

def overlap (U : Set (Euc d)) (n : ℕ) (z x : Euc d) : ℝ :=
  U.indicator (fun _ => (1 : ℝ)) (x - n • z)

theorem overlap_integrable (hU : IsFiniteVolOpen U) (n : ℕ) :
    Integrable (Function.uncurry (overlap U n))
      ((volume.restrict (unit d)).prod (volume.restrict U)) := by
  let _ : IsFiniteMeasure (volume.restrict (unit d)) := isFiniteMeasure_restrict.mpr (unit_fin d)
  let _ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.2.2.ne
  let A := {p : Euc d × Euc d | p.2 - n • p.1 ∈ U}
  have hA : MeasurableSet A := hU.1.measurableSet.preimage
    (show Measurable (fun p : Euc d × Euc d => p.2 - n • p.1) by fun_prop)
  exact (integrable_const (1 : ℝ)).indicator hA

theorem overlap_point (hU : IsFiniteVolOpen U) (n : ℕ) (z : Euc d) :
    vol U ≤ (n : ℝ) * shiftGap U z + ∫ x in U, overlap U n z x := by
  have hm : MeasurableSet (translateSet U (n • z)) := hU.1.measurableSet.preimage
    (show Measurable (fun x : Euc d => x - n • z) by fun_prop)
  have heq : overlap U n z =
      (translateSet U (n • z)).indicator (fun _ => (1 : ℝ)) := by rfl
  rw [heq,setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  have h := measureReal_sdiff_add_inter hm hU.2.2.ne
  change vol (U \ translateSet U (n • z)) + vol (U ∩ translateSet U (n • z)) = vol U at h
  exact h.ge.trans (add_le_add_left (shift_steps hU n z) _)

theorem overlap_fiber (hU : IsFiniteVolOpen U) {n : ℕ} (hn : 0 < n) (x : Euc d) :
    (∫ z in unit d, overlap U n z x) ≤ vol U / (n : ℝ) ^ d := by
  let T := (fun z : Euc d => (-(n : ℝ)) • z) ⁻¹' translateSet U (-x)
  have ht : T = {z | x - n • z ∈ U} := by
    ext z
    simp [T,translateSet,sub_eq_add_neg,add_comm,Nat.cast_smul_eq_nsmul]
  have hm : MeasurableSet T := by
    rw [ht]
    exact hU.1.measurableSet.preimage
      (show Measurable (fun z : Euc d => x - n • z) by fun_prop)
  have hF : (fun z => overlap U n z x) = T.indicator (fun _ => (1 : ℝ)) := by rw [ht]; rfl
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hvol := Measure.addHaar_preimage_smul (volume : Measure (Euc d))
    (neg_ne_zero.mpr hpos.ne') (translateSet U (-x))
  rw [finrank_euclideanSpace_fin,abs_inv,abs_pow,abs_neg,abs_of_pos hpos,trans_measure] at hvol
  change volume T = _ at hvol
  have hfin : volume T ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.2.2.ne
  rw [hF,setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  apply (measureReal_mono Set.inter_subset_right hfin).trans
  rw [measureReal_def,hvol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    mul_comm,← div_eq_mul_inv]
  exact le_rfl

/-- Average the loss of overlap over n times the unit ball, bounding the
translation cost by n times its average on the original unit ball. -/
theorem overlap_bound (hU : IsFiniteVolOpen U) (hM : 0 < sizeAtOne U)
    {n : ℕ} (hn : 0 < n) :
    vol (unit d) * vol U ≤ (n : ℝ) * (sizeAtOne U * unitMoment d) +
      vol U * (vol U / (n : ℝ) ^ d) := by
  have hi := overlap_integrable hU n
  have hi1 : IntegrableOn (fun z => ∫ x in U, overlap U n z x) (unit d) :=
    hi.integral_prod_left
  have hi2 : IntegrableOn (fun x => ∫ z in unit d, overlap U n z x) U :=
    hi.integral_prod_right
  have h1 := integral_mono (integrableOn_const (C := vol U) (unit_fin d))
    (((gap_int hM).const_mul (n : ℝ)).add hi1) (overlap_point hU n)
  have h2 := integral_mono hi2
    (integrableOn_const (C := vol U / (n : ℝ)^d) hU.2.2.ne) (overlap_fiber hU hn)
  change (∫ _ in unit d, vol U) ≤
    ∫ z in unit d, (n : ℝ) * shiftGap U z + ∫ x in U, overlap U n z x at h1
  rw [setIntegral_const,smul_eq_mul,integral_add ((gap_int hM).const_mul (n : ℝ)) hi1,
    integral_const_mul,gap_avg hM,integral_integral_swap hi] at h1
  rw [setIntegral_const,smul_eq_mul] at h2
  exact h1.trans (add_le_add_right h2 _)

/-- If the translation cost is small relative to the volume, choose n at
the scale V/M. The overlap inequality then gives M ≥ B² n / (8 K). -/
theorem growth_algebra {V M B K R : ℝ} (hd : 2 ≤ d)
    (hv : 0 < V) (hm : 0 < M) (hb : 0 < B) (hk : 0 < K) (hr : 0 ≤ R)
    (hs : M / V < B / (2 * K * (R + 1)))
    (ho : ∀ n : ℕ, 0 < n → B * V ≤ (n : ℝ) * (M * K) + V * (V / (n : ℝ) ^ d)) :
    B ^ 2 * R / (8 * K) ≤ M := by
  let y := B * V / (2 * M * K)
  have hy : 0 < y := by unfold y; positivity
  let n := ⌊y⌋₊
  have hn1 : (n : ℝ) ≤ y := Nat.floor_le hy.le
  have hn2 : y < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : R + 1 < y := by
    unfold y
    rw [lt_div_iff₀ (by positivity)]
    linarith only [(div_lt_div_iff₀ hv (by positivity : 0 < 2 * K * (R+1))).mp hs]
  have hnR : R < (n : ℝ) := by linarith only [h1,hn2]
  have hn0 : 0 < n := by exact_mod_cast hr.trans_lt hnR
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (0 : ℝ) < n := hr.trans_lt hnR
  have hlow := (le_div_iff₀ (by positivity : 0 < 2 * M * K)).mp hn1
  have hhigh := (div_lt_iff₀ (by positivity : 0 < 2 * M * K)).mp hn2
  have h2 : B / 2 ≤ V / (n : ℝ) ^ d := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [ho n hn0,hlow]
  have hp := pow_le_pow_right₀ hn hd
  have h3 := (le_div_iff₀ (pow_pos hn' d)).mp h2
  have h4 : B * (n : ℝ) ^ 2 ≤ 2 * V := by
    linarith only [h3,mul_le_mul_of_nonneg_left hp hb.le]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn'
  have h5 := mul_le_mul_of_nonneg_right hn (mul_pos hm hk).le
  linarith only [mul_le_mul_of_nonneg_left h4 hb.le,hhigh,h5,
    mul_lt_mul_of_pos_right hnR (mul_pos (sq_pos_of_pos hb) hn')]

theorem flatGrowth_proof : FlatGrowth := by
  intro d hd U hU hf
  have hs := size_positive hf
  obtain ⟨j,hj⟩ := hs.exists
  have hk := moment_pos hj
  have hb := unit_pos d
  have ht := flatRatio_proof hd hU hf
  rw [tendsto_atTop]
  intro b
  let R := 8 * unitMoment d * max b 0 / vol (unit d) ^ 2
  have hr : 0 ≤ R := by unfold R; positivity
  have h : 0 < vol (unit d) / (2 * unitMoment d * (R + 1)) := by positivity
  filter_upwards [hs, ht.eventually (gt_mem_nhds h)] with i hi h'
  have hg := growth_algebra hd (hU i).vol_pos hi hb hk hr h'
    (fun _ hn => overlap_bound (hU i) hi hn)
  rw [show vol (unit d) ^ 2 * R / (8 * unitMoment d) = max b 0 by
    unfold R; field_simp] at hg
  exact (le_max_left _ _).trans hg

end LocalRanks
end Drum
end
