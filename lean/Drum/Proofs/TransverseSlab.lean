-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseEnergy

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {P : Window n} {v w : Euc (n+1) → ℝ} {U : Set (Euc (n+1))}
    {F : Frame n m} {u : ℝ → Euc m}

def slab (P : Window n) : Set (Euc (n+1)) := {x | x P.i ∈ Icc P.a (P.a + P.b)}

theorem slab_meas (P : Window n) : MeasurableSet (slab P) :=
  measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) P.i).continuous.measurable

theorem slab_mem (P : Window n) (t : ℝ) (y : Euc n) :
    P.point t y ∈ slab P ↔ t ∈ Icc 0 P.b := by
  simp [slab, Window.point, plane]

theorem slab_covers (hp : P.Covers v) : tsupport v ⊆ slab P := by
  intro x hx
  have hh := (hp x hx).1
  change x P.i ∈ Icc P.a (P.a + P.b)
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem slab_integral (P : Window n) {w : Euc (n+1) → ℝ} (hw : IntegrableOn w (slab P)) :
    (∫ x in slab P, w x) = ∫ t in (0 : ℝ)..P.b, sliced P.point w t := by
  have hi := (integrable_indicator_iff (slab_meas P)).mpr hw
  rw [← integral_indicator (slab_meas P), ← (split_integral P.i P.a hi).2,
    intervalIntegral.integral_of_le P.hb.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change sliced P.point _ t = _
  by_cases h : t ∈ Icc 0 P.b
  · rw [indicator_of_mem h]
    exact integral_congr_ae (Eventually.of_forall fun y => indicator_of_mem ((slab_mem P t y).mpr h) _)
  · rw [indicator_of_notMem h]
    unfold sliced
    simp [Set.indicator, slab_mem, h]

theorem trialMap_cont (P : Window n) (h : Modes F) (hu : Continuous u) :
    Continuous (trialMap P F u) := by
  have hd := (drop_smooth (k := 1) P.i).continuous
  refine (P.smooth.continuous.comp hd).mul ?_
  change Continuous (waveSum P F u)
  unfold waveSum synth
  exact continuous_finsetSum _ fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hu.comp (coord_smooth P).continuous)).mul ((h.smooth j).continuous.comp hd)

theorem trialMap_int (P : Window n) (h : Modes F) (hu : Continuous u) :
    IntegrableOn (fun x => trialMap P F u x ^ 2) (slab P) := by
  let K := charts P.i P.a '' (Icc 0 P.b ×ˢ tsupport P.χ)
  have hk : IsCompact K :=
    (isCompact_Icc.prod (show IsCompact (tsupport P.χ) from P.compact)).image (charts _ _).continuous
  have hi : IntegrableOn (fun x => trialMap P F u x ^ 2) K :=
    (show Continuous (fun x => trialMap P F u x ^ 2) from
      (trialMap_cont P h hu).pow 2).continuousOn.integrableOn_compact hk
  rw [← integrable_indicator_iff (slab_meas P)]
  apply ((integrable_indicator_iff hk.measurableSet).mpr hi).mono'
  · exact ((trialMap_cont P h hu).pow 2).aestronglyMeasurable.indicator (slab_meas P)
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hs : x ∈ slab P
    · rw [indicator_of_mem hs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : drop P.i x ∈ tsupport P.χ
      · have he : x ∈ K := by
          have ht : x P.i ∈ Icc P.a (P.a + P.b) := hs
          exact ⟨(x P.i - P.a,drop P.i x), ⟨⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩,hx⟩,
            (charts P.i P.a).right_inv x⟩
        rw [indicator_of_mem he]
      · have he : P.χ (drop P.i x) = 0 := not_ne_iff.mp fun h => hx (subset_tsupport _ h)
        change (P.χ (drop P.i x) * waveSum P F u x) ^ 2 ≤ _
        rw [he, zero_mul, zero_pow (by decide : 2 ≠ (0:ℕ))]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    · rw [indicator_of_notMem hs, abs_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem trialMap_bound (h : Modes F) (hf : Contract F P.χ) (hu : Continuous u) :
    (∫ x in slab P, trialMap P F u x ^ 2) ≤ ∫ t in (0 : ℝ)..P.b, ‖u t‖ ^ 2 := by
  have hi := trialMap_int P h hu
  have he := (split_integral P.i P.a ((integrable_indicator_iff (slab_meas P)).mpr hi)).1
  rw [← integral_indicator (slab_meas P), ← (split_integral P.i P.a ((integrable_indicator_iff (slab_meas P)).mpr hi)).2]
  rw [intervalIntegral.integral_of_le P.hb.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  have ht := (show Continuous (fun t => ‖u t‖ ^ 2) from hu.norm.pow 2).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_Icc (a := (0 : ℝ)) (b := P.b))
  refine integral_mono he ((integrable_indicator_iff measurableSet_Icc).mpr ht) (fun t => ?_)
  change sliced P.point _ t ≤ _
  by_cases hmem : t ∈ Icc 0 P.b
  · rw [indicator_of_mem hmem]
    simp only [sliced, Set.indicator, slab_mem, hmem, ite_true]
    have hx := hf (u t)
    simpa [trialMap, waveSum, Window.point, plane, len2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using hx
  · simp [sliced, Set.indicator, slab_mem, hmem]

end Transverse
end Drum
end
