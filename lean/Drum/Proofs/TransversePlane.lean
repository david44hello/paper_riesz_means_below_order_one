-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseFrame

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ}

/-- Insert the chosen axial variable in the coordinate plane. -/
def insert (i : Fin (n+1)) (t : ℝ) (y : Euc n) : Euc (n+1) :=
  WithLp.toLp 2 (i.insertNth t (fun j => y j))

def plane (i : Fin (n+1)) (a : ℝ) : Plane n := fun t => insert i (a+t)

def drop (i : Fin (n+1)) (x : Euc (n+1)) : Euc n :=
  WithLp.toLp 2 (fun j => x (i.succAbove j))

def transverse (i : Fin (n+1)) (w : Euc (n+1) → ℝ) (x : Euc (n+1)) : Euc n :=
  WithLp.toLp 2 (fun j => pd (i.succAbove j) w x)

theorem transverse_norm (i : Fin (n+1)) (w : Euc (n+1) → ℝ) (x : Euc (n+1)) :
    ‖transverse i w x‖ = √(sq i w x) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, sq, gradSq,
    Fin.sum_univ_succAbove _ i]
  simp [transverse, Real.norm_eq_abs, sq_abs]

@[simp] theorem insert_i (i : Fin (n+1)) (t : ℝ) (y : Euc n) :
    insert i t y i = t := by simp [insert]

@[simp] theorem insert_j (i : Fin (n+1)) (t : ℝ) (y : Euc n) (j : Fin n) :
    insert i t y (i.succAbove j) = y j := by simp [insert]

@[simp] theorem drop_insert (i : Fin (n+1)) (t : ℝ) (y : Euc n) :
    drop i (insert i t y) = y := by ext j; simp [drop]

@[simp] theorem insert_drop (i : Fin (n+1)) (x : Euc (n+1)) :
    insert i (x i) (drop i x) = x := by
  ext j
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · simp
  · simp [drop]

@[fun_prop] theorem drop_smooth (i : Fin (n+1)) {k : ℕ∞ω} : ContDiff ℝ k (drop i) := by
  rw [contDiff_piLp]
  intro j
  exact (EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove j)).contDiff

theorem insert_smooth (i : Fin (n+1)) (t : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (insert i t) := by
  rw [contDiff_piLp]
  intro j
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · simp only [insert_i]; exact contDiff_const
  · simp only [insert_j]; exact (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff

def charts (i : Fin (n+1)) (a : ℝ) : (ℝ × Euc n) ≃ₜ Euc (n+1) where
  toFun := fun z => plane i a z.1 z.2
  invFun := fun x => (x i - a, drop i x)
  left_inv := by intro z; simp [plane]
  right_inv := by intro x; simp [plane]
  continuous_toFun := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := 1)
    rw [contDiff_piLp]
    intro j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp only [plane, insert_i]; fun_prop
    · simp only [plane, insert_j]; fun_prop
  continuous_invFun := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).prodMk
    (drop_smooth (k := 1) i).continuous

theorem plane_measure (i : Fin (n+1)) (a : ℝ) :
    MeasurePreserving (charts i a) (volume.prod volume) volume := by
  have h := (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    ((MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i)).comp
      ((measurePreserving_add_left (volume : Measure ℝ) a).prod
        (PiLp.volume_preserving_ofLp (Fin n))))
  exact h

theorem split_integral (i : Fin (n+1)) (a : ℝ) {w : Euc (n+1) → ℝ} (hw : Integrable w) :
    Integrable (sliced (plane i a) w) ∧ (∫ t, sliced (plane i a) w t) = ∫ x, w x := by
  have hi := (plane_measure i a).integrable_comp_of_integrable hw
  refine ⟨hi.integral_prod_left, ?_⟩
  exact (integral_prod _ hi).symm.trans
    ((plane_measure i a).integral_comp (charts i a).measurableEmbedding w)

theorem compact_slice (i : Fin (n+1)) (t : ℝ) {w : Euc (n+1) → ℝ} (hw : HasCompactSupport w) :
    HasCompactSupport (fun y => w (insert i t y)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport w) from hw).image (drop_smooth (k := 1) i).continuous)
  exact fun y hy => ⟨insert i t y, subset_tsupport w hy, drop_insert _ _ _⟩

theorem support_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {w : X → ℝ} (hs : MeasurableSet s) (hw : ∀ x, w x ≠ 0 → x ∈ s) :
    (∫ x in s, w x ∂μ) = ∫ x, w x ∂μ := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx _
    · exact (indicator_of_notMem hx _).trans (not_ne_iff.mp (mt (hw x) hx)).symm)

theorem slices_of_compact {U : Set (Euc (n+1))} (hU : IsFiniteVolOpen U)
    {a b : ℝ} (hb : 0 < b) {i : Fin (n+1)}
    {w : Euc (n+1) → ℝ} (hw : HasCompactSupport w) (hc : Continuous w)
    (hs : tsupport w ⊆ U) (hi : ∀ x ∈ tsupport w, x i - a ∈ Ioc 0 b) :
    Slices (plane i a) b U w := by
  obtain ⟨hint, he⟩ := split_integral i a (hc.integrable_of_hasCompactSupport hw)
  refine ⟨fun t => (hc.comp (insert_smooth (k := 1) i (a + t)).continuous).integrable_of_hasCompactSupport
      (compact_slice i _ hw), hint.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le hb.le, support_integral hU.1.measurableSet
    (fun x hx => hs (subset_tsupport w hx))]
  refine (support_integral measurableSet_Ioc ?_).trans he
  intro t ht
  by_contra hn
  apply ht
  unfold sliced
  have hz : (fun y => w (plane i a t y)) = (fun _ => (0 : ℝ)) := by
    ext y
    by_contra hh
    have hm := hi _ (subset_tsupport w hh)
    simp only [plane, insert_i, add_sub_cancel_left] at hm
    exact hn hm
  rw [hz, integral_zero]

end Transverse
end Drum
end
