-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialModel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {v : Euc d → ℝ} {a b t : ℝ}

def ray (R : Direction d) (v : Euc d → ℝ) (t : ℝ) (p : Plane d) :=
  fderiv ℝ v (coords R (t,p)) (coords R (1,0))

theorem deriv_ray (R : Direction d) (hv : compactTest v) (t : ℝ) (z : Plane d) :
    HasDerivAt (fun s : ℝ => slice R s v z) (ray R v t z) t := by
  have hh : HasDerivAt (fun s : ℝ => (s,z)) ((1:ℝ),(0 : Plane d)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have hc := (coords R).hasFDerivAt.comp_hasDerivAt t hh
  exact ((hv.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hc

theorem pd_slice (R : Direction d) (hv : compactTest v) (t : ℝ) (z : Plane d) (i : Fin (d-1)) :
    pd i (slice R t v) z = fderiv ℝ v (coords R (t,z))
      (coords R (0,EuclideanSpace.single i 1)) := by
  let P := ContinuousLinearMap.inr ℝ ℝ (Plane d)
  have hh : HasFDerivAt (fun y : Plane d => (t,y)) P z := by
    simpa [P,Function.comp_def] using (P.hasFDerivAt (x := z)).const_add (t,(0:Plane d))
  have hc := (coords R).hasFDerivAt.comp z hh
  have hf := ((hv.1.differentiable (by simp)) (coords R (t,z))).hasFDerivAt.comp z hc
  unfold pd
  exact DFunLike.congr_fun hf.fderiv (EuclideanSpace.single i 1)

theorem split_grad (R : Direction d) (hv : compactTest v) (t : ℝ) (z : Plane d) :
    gradSq v (coords R (t,z)) = ray R v t z ^ 2 + gradSq (slice R t v) z := by
  let l := fderiv ℝ v (coords R (t,z))
  let g := (InnerProductSpace.toDual ℝ (Euc d)).symm l
  have hg (w) : ⟪g,w⟫ = fderiv ℝ v (coords R (t,z)) w :=
    InnerProductSpace.toDual_symm_apply
  have h1 : gradSq v (coords R (t,z)) = ‖g‖^2 := by
    unfold gradSq pd
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hg]
    simp [EuclideanSpace.inner_single_right]
  rw [h1,gradSq,ray,← hg]
  simp_rw [pd_slice R hv,← hg]
  obtain ⟨⟨s,p⟩,he⟩ := (coords R).surjective g
  rw [← he,coords_norm]
  simp_rw [coords_inner]
  simp [EuclideanSpace.norm_sq_eq,EuclideanSpace.inner_single_right]

theorem coord_dist (R : Direction d) (a b : ℝ) (z : Plane d) :
    dist (coords R (a,z)) (coords R (b,z)) = |a-b| := by
  rw [dist_eq_norm,← map_sub,show (a,z)-(b,z) = (a-b,(0:Plane d)) by simp]
  have h := coords_norm R (a-b) 0
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at h
  nlinarith [sq_abs (a-b),abs_nonneg (a-b),norm_nonneg (coords R (a-b,0))]

theorem mem_slice_support (R : Direction d) {z : Plane d}
    (hz : z ∈ tsupport (slice R t v)) : coords R (t,z) ∈ tsupport v :=
  tsupport_comp_subset_preimage v (show Continuous (fun y => coords R (t,y)) by fun_prop) hz

theorem in_box (R : Direction d) {z : Plane d}
    (hz : coords R (t,z) ∈ Metric.ball (0:Euc d) r) : |t| < r ∧ ‖z‖ < r := by
  rw [Metric.mem_ball,dist_zero_right] at hz
  refine ⟨lt_of_le_of_lt ?_ hz,(section_le R t z).trans_lt hz⟩
  nlinarith [coords_norm R t z,norm_nonneg (coords R (t,z)),sq_abs t,sq_nonneg ‖z‖]

theorem slice_test (R : Direction d) (hv : compactTest v)
    (hs : tsupport v ⊆ Metric.ball 0 r) (t : ℝ) :
    slice R t v ∈ testFunctions (Metric.closedBall 0 r) := by
  have hsub : tsupport (slice R t v) ⊆ Metric.closedBall (0:Plane d) r := by
    intro z hz
    simpa [Metric.mem_closedBall] using (in_box R (hs (mem_slice_support R hz))).2.le
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Plane d => coords R (t,z)) :=
    (coords R).contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨hv.1.comp hc,(isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hsub,hsub⟩

theorem slice_margin (R : Direction d) (hv : compactTest v)
    (hs : tsupport v ⊆ Metric.ball 0 r) {K : Set (Euc d)} {δ : ℝ}
    (hK : tsupport v ⊆ K) (hu : Metric.thickening δ K ⊆ U) (hab : |a-b| < δ) :
    slice R b v ∈ testFunctions (sectionAt R U a) := by
  have hc := slice_test R hv hs b
  refine ⟨hc.1,hc.2.1,fun z hz => ?_⟩
  exact hu (Metric.mem_thickening_iff.mpr ⟨_,hK (mem_slice_support R hz),
    by rw [coord_dist]; exact hab⟩)

end Axial
end Drum
end
