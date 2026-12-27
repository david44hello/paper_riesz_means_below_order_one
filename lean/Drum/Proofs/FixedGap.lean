-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedDirection

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Duality for the symmetric difference of two open sets -/

variable {V : Set (Euc d)}

theorem translate_open (hU : IsOpen U) (q : Euc d) : IsOpen (translateSet U q) :=
  hU.preimage (continuous_id.sub (continuous_const (y := q)))

theorem translate_finite (hU : IsFiniteVolOpen U) (q : Euc d) :
    IsFiniteVolOpen (translateSet U q) := by
  have h := hU.vol_pos
  rw [← vol_translateSet U q] at h
  exact ⟨translate_open hU.1 q, ENNReal.toReal_pos_iff.mp h⟩

theorem measurable_shiftGap (hU : IsOpen U) : Measurable (shiftGap U) := by
  let s (q : Euc d) := (U \ translateSet U q) ∪ (translateSet U q \ U)
  have hs (q) : MeasurableSet (s q) :=
    (hU.measurableSet.diff (translate_open hU q).measurableSet).union
      ((translate_open hU q).measurableSet.diff hU.measurableSet)
  have hm : MeasurableSet {p : Euc d × Euc d | p.2 ∈ s p.1} := by
    have h1 := hU.measurableSet.preimage (show Measurable (fun p : Euc d × Euc d => p.2) from measurable_snd)
    have h2 := hU.measurableSet.preimage
      (show Measurable (fun p : Euc d × Euc d => p.2 - p.1) by fun_prop)
    exact (h1.diff h2).union (h2.diff h1)
  have hf : Measurable (Function.uncurry fun q => (s q).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hm
  have h := hf.lintegral_prod_right (ν := volume)
  have he (q) : (∫⁻ y, (s q).indicator (fun _ => (1 : ℝ≥0∞)) y) = volume (s q) :=
    lintegral_indicator_one (hs q)
  simp_rw [he] at h
  exact h.ennreal_toReal

private theorem sdiff_finite (hU : IsFiniteVolOpen U) (V : Set (Euc d)) :
    volume (U \ V) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU.2.2).ne

theorem shiftGap_eq (hU : IsFiniteVolOpen U) (q : Euc d) :
    shiftGap U q = vol (U \ translateSet U q) + vol (translateSet U q \ U) := by
  have hV := translate_finite hU q
  exact measureReal_union (Set.disjoint_left.mpr fun _ ha hb => ha.2 hb.1)
    (hV.1.measurableSet.diff hU.1.measurableSet) (sdiff_finite hU _) (sdiff_finite hV _)

theorem fluctuation_eq {f : Euc d → ℝ} (hU : IsOpen U) (hV : IsOpen V) (hf : Test f) :
    (∫ x in U, f x) - (∫ x in V, f x) =
    (∫ x in U \ V, f x) - (∫ x in V \ U, f x) := by
  have hi := hU.measurableSet.inter hV.measurableSet
  have h1 : U \ V = U \ (U ∩ V) := by ext; simp
  have h2 : V \ U = V \ (U ∩ V) := by ext; simp
  rw [h1, h2, setIntegral_sdiff hi hf.int.integrableOn inter_subset_left,
    setIntegral_sdiff hi hf.int.integrableOn inter_subset_right]
  ring

theorem fluctuation_le (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) (f : Probe d) :
    (∫ x in U, f.val x) - (∫ x in V, f.val x) ≤ vol (V \ U) + vol (U \ V) := by
  rw [fluctuation_eq hU.1 hV.1 f.property.1]
  have hu := integral_mono (f.property.1.int.integrableOn (s := U \ V))
    (integrableOn_const (sdiff_finite hU V) (C := (1 : ℝ)))
    (fun x => (abs_le.mp (f.property.2 x)).2)
  have hv := integral_mono (integrableOn_const (sdiff_finite hV U) (C := (-1 : ℝ)))
    (f.property.1.int.integrableOn (s := V \ U)) (fun x => (abs_le.mp (f.property.2 x)).1)
  simp only [setIntegral_const, smul_eq_mul, mul_one, mul_neg, Measure.real] at hu hv
  unfold vol
  linarith

theorem cutoff_sdiff (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Euc d → ℝ, Test f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      vol (U \ V) ≤ δ + ((∫ x in U, f x) - (∫ x in V, f x)) := by
  obtain ⟨K, hk, hc, hδ'⟩ := hU.1.measurableSet.exists_isCompact_sdiff_lt hU.2.2.ne
    (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨f, hf, hfb, h1, h0⟩ := cutoff hc hU.1 hk
  refine ⟨f, hf, hfb, ?_⟩
  rw [fluctuation_eq hU.1 hV.1 hf]
  have hz : (∫ x in V \ U, f x) = 0 := by
    rw [setIntegral_congr_fun (hV.1.measurableSet.diff hU.1.measurableSet)
      (g := fun _ => 0) (fun _ hx => h0 _ hx.2)]
    simp
  rw [hz, sub_zero]
  have hh : vol ((U \ V) \ K) ≤ δ := by
    have ht : volume ((U \ V) \ K) < ENNReal.ofReal δ :=
      lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left Set.sdiff_subset)) hδ'
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht.le).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have he : vol ((U \ V) ∩ K) = ∫ x in (U \ V) ∩ K, f x := by
    rw [setIntegral_congr_fun ((hU.1.measurableSet.diff hV.1.measurableSet).inter hc.measurableSet)
      (g := fun _ => 1) (fun _ hx => h1 _ hx.2), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hi : vol ((U \ V) ∩ K) ≤ ∫ x in U \ V, f x := by
    rw [he]
    exact setIntegral_mono_set hf.int.integrableOn (Eventually.of_forall fun x => (hfb x).1)
      (Eventually.of_forall fun _ hx => hx.1)
  exact (measureReal_sdiff_add_inter hc.measurableSet (sdiff_finite hU V)).symm.le.trans
    (add_le_add hh hi)

theorem fluctuation_upper (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) {c : ℝ}
    (H : ∀ f : Probe d, (∫ x in U, f.val x) - (∫ x in V, f.val x) ≤ c) :
    vol (V \ U) + vol (U \ V) ≤ c := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (ht.add ht).add_const c
  rw [zero_add, zero_add] at hlim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨f, hf, hf1, h1⟩ := cutoff_sdiff hU hV hδ
  obtain ⟨g, hg, hg1, h2⟩ := cutoff_sdiff hV hU hδ
  have hb (x) : |(f - g) x| ≤ 1 := by
    rw [Pi.sub_apply, abs_sub_le_iff]
    constructor <;> linarith [(hf1 x).1, (hf1 x).2, (hg1 x).1, (hg1 x).2]
  have he := H ⟨f - g, hf.sub hg, hb⟩
  simp only [Pi.sub_apply, integral_sub hf.int.integrableOn hg.int.integrableOn] at he
  linarith

end Fixed
end Drum
end
