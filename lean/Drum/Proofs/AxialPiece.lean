-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialDeriv
public import Drum.Proofs.AxialApply

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {v : Euc d → ℝ} {a b t : ℝ}

theorem off_support {x : Euc d} (hx : x ∉ tsupport v) :
    v x = 0 ∧ gradSq v x = 0 := by
  have hd : x ∉ tsupport (fderiv ℝ v) := fun h => hx (tsupport_fderiv_subset ℝ h)
  have hz : fderiv ℝ v x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hd).eq_of_nhds
  exact ⟨(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds,by simp [gradSq,pd,hz]⟩

theorem grad_cont (hv : compactTest v) : Continuous (gradSq v) := by
  unfold gradSq pd
  have hc := hv.1.continuous_fderiv (by simp)
  fun_prop

theorem energy_int (hv : compactTest v) : Integrable (gradSq v) := by
  apply (grad_cont hv).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hv.2.1
  exact fun x hx => (off_support hx).2

theorem sq_int (hv : compactTest v) : Integrable (fun x => (v x)^2) :=
  (show Continuous (fun x => (v x)^2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hv.2.1.comp_left (g := fun x : ℝ => x^2) (by norm_num))

theorem ray_cont (R : Direction d) (hv : compactTest v) (z : Plane d) :
    Continuous (fun t => ray R v t z) := by
  unfold ray
  have hc := hv.1.continuous_fderiv (by simp)
  fun_prop

def averageRay (R : Direction d) (v : Euc d → ℝ) (a b : ℝ) (z : Plane d) :=
  ∫ s in Icc (0:ℝ) 1, ray R v ((b-a)*s+a) z

theorem averageRay_diag (R : Direction d) (v : Euc d → ℝ) (a : ℝ) (z : Plane d) :
    averageRay R v a a z = ray R v a z := by
  simp [averageRay,Real.volume_real_Icc]

theorem averageRay_eq (R : Direction d) (hv : compactTest v) (hab : a < b) (z : Plane d) :
    averageRay R v a b z = (b-a)⁻¹ * (slice R b v z - slice R a v z) := by
  let f := fun t => ray R v t z
  have h : (∫ t in a..b, f t) = slice R b v z - slice R a v z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv_ray R hv t z)
      ((ray_cont R hv z).intervalIntegrable _ _)
  rw [averageRay,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t => f (t+a)) (sub_pos.mpr hab).ne',
    intervalIntegral.integral_comp_add_right f a,mul_zero,mul_one,zero_add,sub_add_cancel,h,
    smul_eq_mul]

def piece (R : Direction d) (v : Euc d → ℝ) (a b : ℝ) (z : Plane d) :=
  averageRay R v a b z ^ 2 + gradSq (mean (slice R a v) (slice R b v)) z -
    (mean (slice R a v) (slice R b v) z)^2

def surface (R : Direction d) (r : ℝ) (v : Euc d → ℝ) (a b : ℝ) :=
  ∫ z in Metric.closedBall (0:Plane d) r, piece R v a b z

theorem mean_self (w : Euc d → ℝ) : mean w w = w := by
  ext x; simp [mean]; ring

theorem piece_diag (R : Direction d) (hv : compactTest v) (t : ℝ) (z : Plane d) :
    piece R v t t z = gradSq v (coords R (t,z)) - (v (coords R (t,z)))^2 := by
  rw [piece,averageRay_diag,mean_self,← split_grad R hv]; rfl

theorem surface_diag (R : Direction d) (hv : compactTest v) (hs : tsupport v ⊆ Metric.ball 0 r)
    (t : ℝ) : surface R r v t t =
    ∫ z, gradSq v (coords R (t,z)) - (v (coords R (t,z)))^2 := by
  simp_rw [surface,piece_diag R hv]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have hn : coords R (t,z) ∉ tsupport v := fun hm =>
    hz (by simpa [Metric.mem_closedBall] using (in_box R (hs hm)).2.le)
  simp [(off_support hn).1,(off_support hn).2]

theorem diagonal (R : Direction d) (hv : compactTest v) (hs : tsupport v ⊆ Metric.ball 0 r)
    (hr : 0 < r) : (∫ t in -r..r, surface R r v t t) = energy v - mass v := by
  let f (x : Euc d) := gradSq v x - (v x)^2
  have hf : Integrable f := (energy_int hv).sub (sq_int hv)
  have hp := ((coords_mp R).integrable_comp hf.aestronglyMeasurable).mpr hf
  have h : ∀ t ∉ Icc (-r) r, (∫ z, (f ∘ coords R) (t,z)) = 0 := by
    intro t ht
    have hz (z : Plane d) : coords R (t,z) ∉ tsupport v :=
      fun hm => ht (abs_le.mp (in_box R (hs hm)).1.le)
    have he (z : Plane d) : (f ∘ coords R) (t,z) = 0 := by
      simp [f,(off_support (hz z)).1,(off_support (hz z)).2]
    simp_rw [he,integral_zero]
  simp_rw [surface_diag R hv hs]
  rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r), ← integral_Icc_eq_integral_Ioc]
  change (∫ t in Icc (-r) r, ∫ z, (f ∘ coords R) (t,z)) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h, ← integral_prod _ hp]
  exact ((coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding f).trans
    (integral_sub (energy_int hv) (sq_int hv))

theorem surface_eq (R : Direction d) (hv : compactTest v) (hs : tsupport v ⊆ Metric.ball 0 r)
    (hab : a < b) :
    (b-a) * surface R r v a b = localQ (b-a) (slice R a v) (slice R b v) := by
  let u := slice R a v
  let w := slice R b v
  let K := Metric.closedBall (0:Plane d) r
  have hu := slice_test R hv hs a
  have hw := slice_test R hv hs b
  have hm : mean u w ∈ testFunctions K :=
    (testFunctions _).smul_mem _ ((testFunctions _).add_mem hu hw)
  have hd : w-u ∈ testFunctions K := (testFunctions _).sub_mem hw hu
  let f (z : Plane d) := ((b-a)⁻¹)^2 * ((w-u) z)^2 + gradSq (mean u w) z - (mean u w z)^2
  have he : surface R r v a b = ∫ z, f z := by
    have he' : piece R v a b = f := by
      funext z
      rw [piece,averageRay_eq R hv hab,mul_pow]; rfl
    rw [surface,he']
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    obtain ⟨h1,h2⟩ := off_support (show z ∉ tsupport (mean u w) from fun h => hz (hm.2.2 h))
    have h3 := (off_support (show z ∉ tsupport (w-u) from fun h => hz (hd.2.2 h))).1
    unfold f
    rw [h1,h2,h3]; ring
  have hi := sq_int (compact_of_mem hd)
  have hi' := energy_int (compact_of_mem hm)
  have hi'' := sq_int (compact_of_mem hm)
  rw [he]
  unfold f
  have hsum : Integrable (fun z => ((b-a)⁻¹)^2 * ((w-u) z)^2 + gradSq (mean u w) z) :=
    (hi.const_mul _).add hi'
  rw [integral_sub hsum hi'',integral_add (hi.const_mul _) hi',
    integral_const_mul]
  change (b-a)*(((b-a)⁻¹)^2 * mass (w-u) + energy (mean u w) - mass (mean u w)) =
    localQ (b-a) u w
  have hp := sub_pos.mpr hab
  unfold localQ
  field_simp
  ring

end Axial
end Drum
end
