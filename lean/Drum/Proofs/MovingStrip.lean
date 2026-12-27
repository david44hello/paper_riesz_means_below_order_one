-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingLocal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A3, deterministic part. Deformations of the tangent strip are
controlled by translating its two endpoints by the same tolerance. -/

variable {Z : Set (Euc d)}

theorem sample_compact (hZ : Sample Z) : IsCompact Z := hZ.elim And.left (fun h => h.1.isCompact)

theorem sample_zero (hZ : Sample Z) : (0:Euc d) ∈ Z := hZ.elim (fun h => h.2.2) And.right

theorem width_attained (hZ : Sample Z) (n : Euc d) :
    ∃ z ∈ Z, width Z n = -⟪z,n⟫ ∧ ∀ y ∈ Z, -⟪y,n⟫ ≤ width Z n := by
  obtain ⟨z,hz,hm⟩ := (sample_compact hZ).exists_isMaxOn ⟨0,sample_zero hZ⟩
    (show ContinuousOn (fun z => -⟪z,n⟫) Z by fun_prop)
  have he : width Z n = -⟪z,n⟫ := by
    apply le_antisymm
    · refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro _ (rfl|⟨y,hy,rfl⟩)
      · simpa using hm (sample_zero hZ)
      · exact hm hy
    · have hb := (((sample_compact hZ).image
        (show Continuous (fun y => -⟪y,n⟫) by fun_prop)).insert 0).bddAbove
      exact le_csSup hb (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hz))
  exact ⟨z,hz,he,fun y hy => (show -⟪y,n⟫ ≤ -⟪z,n⟫ from hm hy).trans_eq he.symm⟩

theorem width_continuous (hZ : Sample Z) : Continuous (width Z) := by
  have h (n m : Euc d) : width Z n - width Z m ≤ radius Z * dist n m := by
    obtain ⟨z,hz,h1,_⟩ := width_attained hZ n
    obtain ⟨_,_,_,h2⟩ := width_attained hZ m
    rw [h1, dist_eq_norm]
    have hi := (abs_real_inner_le_norm z (n-m)).trans
      (mul_le_mul_of_nonneg_right ((radius_bound (sample_compact hZ)).2 z hz) (norm_nonneg _))
    rw [inner_sub_right] at hi
    linarith [(abs_le.mp hi).1, h2 z hz]
  apply LipschitzWith.continuous (K := ⟨radius Z,(radius_bound (sample_compact hZ)).1⟩)
  apply LipschitzWith.of_dist_le_mul
  intro n m
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h n m, by rw [dist_comm]; exact h m n⟩
variable {C : Coordinates d} {m : ℕ → ℝ}

theorem width_integrable (hZ : Sample Z) (i : ℕ) :
    Integrable (width Z) (C.ν i) := by
  let := (C.normal i).1
  refine (integrable_const (radius Z)).mono' (width_continuous hZ).aestronglyMeasurable ?_
  filter_upwards [(C.normal i).2] with n hn
  obtain ⟨hp,hu⟩ := width_bound (sample_compact hZ) (Subset.refl _) hn
  rwa [Real.norm_eq_abs, abs_of_nonneg hp]

theorem width_nonneg (hZ : Sample Z) (n : Euc d) : 0 ≤ width Z n := by
  obtain ⟨_,_,_,h⟩ := width_attained hZ n
  simpa using h _ (sample_zero hZ)

def strip (C : Coordinates d) (Z : Set (Euc d)) (a b : ℝ) (i : ℕ) :=
  band C i (fun _ => a) (fun n => width Z n + b)

theorem strip_volume (ht : TubeLaw m C) (hZ : Sample Z) (ε : ℝ) (he : 0 < ε) :
    (∀ᶠ i in atTop, volume (strip C Z (-ε) ε i) < ⊤) ∧
    (∀ᶠ i in atTop, volume (strip C Z ε (-ε) i) < ⊤) ∧
    ∀ᶠ i in atTop,
      vol (strip C Z (-ε) ε i) / m i ≤ meanWidth (C.ν i) Z + 3*ε ∧
      meanWidth (C.ν i) Z - 3*ε ≤ vol (strip C Z ε (-ε) i) / m i := by
  obtain ⟨hu,hu'⟩ := ht (fun _ => -ε) (fun n => width Z n + ε)
    continuous_const ((width_continuous hZ).add continuous_const)
  obtain ⟨hl,hl'⟩ := ht (fun _ => ε) (fun n => width Z n + -ε)
    continuous_const ((width_continuous hZ).add continuous_const)
  refine ⟨hu,hl,?_⟩
  filter_upwards [hu'.eventually (gt_mem_nhds he), hl'.eventually (lt_mem_nhds (neg_neg_of_pos he))]
    with i hi hj
  let := (C.normal i).1
  have hw := width_integrable (C := C) hZ i
  have ha (n : Euc d) : max (width Z n + ε - -ε) 0 = width Z n + 2*ε := by
    rw [max_eq_left (by linarith [width_nonneg hZ n])]; ring
  simp_rw [ha, integral_add hw (integrable_const _), integral_const, probReal_univ, one_smul] at hi
  have hb : (∫ n, width Z n + -ε - ε ∂C.ν i) ≤
      ∫ n, max (width Z n + -ε - ε) 0 ∂C.ν i := by
    have hj' : Integrable (fun n => width Z n + -ε - ε) (C.ν i) :=
      (hw.add (integrable_const _)).sub (integrable_const _)
    refine integral_mono hj' ?_ (fun _ => le_max_left _ _)
    refine hj'.abs.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall ?_)
    · have := width_continuous hZ; fun_prop
    · intro n
      simp only [Real.norm_eq_abs]
      grind
  rw [integral_sub (f := fun n => width Z n + -ε) (hw.add (integrable_const _))
    (integrable_const _), integral_add hw (integrable_const _)] at hb
  simp only [integral_const, probReal_univ, one_smul] at hb
  unfold strip meanWidth
  constructor <;> linarith

end Moving
end Drum
end
