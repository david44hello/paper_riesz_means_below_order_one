-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialPiece

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {m : ℕ} {A : Euc m →ₗ[ℝ] (Euc d → ℝ)}

theorem lin_expansion (A : Euc m →ₗ[ℝ] (Euc d → ℝ)) (c : Euc m) :
    A c = ∑ i, c i • A (EuclideanSpace.single i 1) := by
  rw [show (∑ i, c i • A (EuclideanSpace.single i 1)) =
      A (∑ i, c i • EuclideanSpace.single i 1) by simp only [map_sum,map_smul]]
  congr 1
  ext j
  simp [Pi.single_apply]

theorem eval_cont (ha : ∀ c, compactTest (A c)) :
    Continuous (fun x : Euc m × Euc d => A x.1 x.2) := by
  have he (x : Euc m × Euc d) :
      A x.1 x.2 = ∑ i, x.1 i * A (EuclideanSpace.single i 1) x.2 := by
    rw [lin_expansion A x.1]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (by fun_prop : Continuous (fun x : Euc m × Euc d => x.1 i)).mul
    ((ha _).1.continuous.comp continuous_snd)

theorem deriv_cont (ha : ∀ c, compactTest (A c)) :
    Continuous (fun x : Euc m × Euc d => fderiv ℝ (A x.1) x.2) := by
  have he (x : Euc m × Euc d) :
      fderiv ℝ (A x.1) x.2 = ∑ i, x.1 i • fderiv ℝ (A (EuclideanSpace.single i 1)) x.2 := by
    rw [lin_expansion A x.1,fderiv_sum]
    · exact Finset.sum_congr rfl fun i _ =>
        fderiv_const_smul ((ha _).1.differentiable (by simp) _) _
    · exact fun i _ => ((ha _).1.differentiable (by simp) _).const_smul _
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (by fun_prop : Continuous (fun x : Euc m × Euc d => x.1 i)).smul
    (((ha _).1.continuous_fderiv (by simp)).comp continuous_snd)

theorem pd_mean {u v : Euc d → ℝ} (hu : compactTest u) (hv : compactTest v)
    (i : Fin d) (z : Euc d) :
    pd i (mean u v) z = 1/2*(pd i u z + pd i v z) := by
  have hdu := hu.1.differentiable (by simp) z
  have hdv := hv.1.differentiable (by simp) z
  unfold pd mean
  rw [fderiv_const_smul (hdu.add hdv),fderiv_add hdu hdv]
  rfl

abbrev Params (m d : ℕ) := (Euc m × ℝ × ℝ) × Plane d

theorem av_cont (R : Direction d) (ha : ∀ c, compactTest (A c)) :
    Continuous (fun x : Params m d => averageRay R (A x.1.1) x.1.2.1 x.1.2.2 x.2) := by
  unfold averageRay
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  let f (x : Params m d × ℝ) :=
    (x.1.1.1, coords R ((x.1.1.2.2-x.1.1.2.1)*x.2+x.1.1.2.1,x.1.2))
  have hc : Continuous f := by unfold f; fun_prop
  exact ((deriv_cont ha).comp hc).clm_apply continuous_const

theorem surf_cont (R : Direction d) (ha : ∀ c, A c ∈ testFunctions (Metric.ball 0 r)) :
    Continuous (fun x : Euc m × ℝ × ℝ => surface R r (A x.1) x.2.1 x.2.2) := by
  have hv : ∀ c, compactTest (A c) := fun c => compact_of_mem (ha c)
  have hs c t : compactTest (slice R t (A c)) :=
    compact_of_mem (slice_test R (hv c) (ha c).2.2 t)
  have he (t : Params m d → ℝ) (ht : Continuous t) :
      Continuous (fun x : Params m d => slice R (t x) (A x.1.1) x.2) :=
    (eval_cont hv).comp
      (show Continuous (fun x : Params m d => (x.1.1,coords R (t x,x.2))) by fun_prop)
  have hp (t : Params m d → ℝ) (ht : Continuous t) (i : Fin (d-1)) :
      Continuous (fun x : Params m d => pd i (slice R (t x) (A x.1.1)) x.2) := by
    simp_rw [fun c => pd_slice R (hv c)]
    exact ((deriv_cont hv).comp
      (show Continuous (fun x : Params m d => (x.1.1,coords R (t x,x.2))) by fun_prop)).clm_apply
        continuous_const
  let a := fun x : Params m d => x.1.2.1
  let b := fun x : Params m d => x.1.2.2
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have hgrad : Continuous (fun x : Params m d =>
      gradSq (mean (slice R (a x) (A x.1.1)) (slice R (b x) (A x.1.1))) x.2) := by
    unfold gradSq
    refine continuous_finsetSum _ fun i _ => ?_
    simp_rw [fun c t u => pd_mean (hs c t) (hs c u)]
    exact (continuous_const.mul ((hp a ca i).add (hp b cb i))).pow 2
  have hm : Continuous (fun x : Params m d =>
      mean (slice R (a x) (A x.1.1)) (slice R (b x) (A x.1.1)) x.2) :=
    continuous_const.mul ((he a ca).add (he b cb))
  unfold surface
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_closedBall _ _)
  exact (((av_cont R hv).pow 2).add hgrad).sub (hm.pow 2)

end Axial
end Drum
end
