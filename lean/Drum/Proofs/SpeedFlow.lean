-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SpeedPath
public import Drum.Proofs.Angles
public import Drum.Proofs.NeumannOrigin

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Speed
open Matrix Complex
open scoped Matrix.Norms.Operator
open Phase
variable {m : ℕ}

open Neumann

lemma terminal_basis {R X Y : Mat m} {W : CMat m} {θ : Fin m → ℝ}
    (hu : IsUnit (waveCoord R X Y (-I)))
    (he : ∃ w : Fin m → CVec m, LinearIndependent ℂ w ∧ ∀ i,
        W *ᵥ w i = Complex.exp ((θ i : ℂ) * I) • w i) :
    Terminal R X Y W θ := by
  obtain ⟨w, hw, h⟩ := he
  let B := waveCoord R X Y (-I)
  let v (i : Fin m) := B⁻¹ *ᵥ w i
  have hv (i : Fin m) : B *ᵥ v i = w i := by
    unfold v
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  refine ⟨v, LinearIndependent.of_comp B.mulVecLin ?_, ?_⟩
  · convert hw using 1
    exact funext hv
  · intro i
    change W *ᵥ (B *ᵥ v i) = _ • (B *ᵥ v i)
    rw [hv]
    exact h i

lemma phase_cont {R : Mat m} {L : ℝ → Mat m} {b : ℝ}
    (hl : ContinuousOn L (Icc 0 b)) :
    ContinuousOn (freeEndsCorrection R L) (Icc 0 b) ∧ ContinuousOn (phaseBound R L) (Icc 0 b) := by
  have hcorr : ContinuousOn (freeEndsCorrection R L) (Icc 0 b) :=
    (continuousOn_const.mul (hl.sub continuousOn_const)).mul continuousOn_const
  exact ⟨hcorr, continuousOn_const.sub (Transverse.trace_cont.comp_continuousOn hcorr)⟩

lemma velocity_cont {F : Mat m} {C : ℝ → Mat m} {W : ℝ → CMat m} {b : ℝ}
    (hc : ContinuousOn C (Icc 0 b)) (hw : ContinuousOn W (Icc 0 b)) :
    ContinuousOn (fun t => velocity F (C t) (W t)) (Icc 0 b) := by
  have hreal : Continuous (Matrix.trace (R := ℝ) (n := Fin m)) :=
    continuous_id.matrix_trace
  have hcpx : Continuous (Matrix.trace (R := ℂ) (n := Fin m)) :=
    continuous_id.matrix_trace
  have hlift : Continuous (liftMat (m := m)) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hprod := (hlift.comp_continuousOn hc).mul hw
  exact continuousOn_const.add (((hreal.comp_continuousOn hc).sub
    (Complex.continuous_re.comp_continuousOn (hcpx.comp_continuousOn hprod))).div_const 2)

lemma time_slice {W : ℝ → ℝ → CMat m} {a b : ℝ} (ha : a < 0)
    (hw : ContinuousOn (Function.uncurry W) (Icc a 0 ×ˢ Icc 0 b)) :
    ContinuousOn (W 0) (Icc 0 b) := by
  let f := fun t : ℝ => ((0:ℝ),t)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have hmap : MapsTo f (Icc 0 b) (Icc a 0 ×ˢ Icc 0 b) :=
    fun _ ht => ⟨right_mem_Icc.mpr ha.le,ht⟩
  have hg := hw.comp hf.continuousOn hmap
  simpa only [Function.comp_def, Function.uncurry_apply_pair, f] using hg

set_option maxHeartbeats 320000 in
theorem flow : NeumannFlow := by
  intro m R hr L b hb hl hs
  obtain ⟨X,Y,hxy,hx,hy,hu,hc,a,ha,hp⟩ := exists_origin hr hb hl hs
  let W := originW R X Y
  have hz := left_mem_Icc.mpr hb.le
  have hw : ContinuousOn (Function.uncurry W) (Icc a 0 ×ˢ Icc 0 b) :=
    (originW_continuousOn hx hy hu).mono (fun _ h => ⟨mem_univ _,h.2⟩)
  obtain ⟨θ,φ,htheta,hstart,hvec,hφ,h0,hbφ,he⟩ := angular_lift_unconditional ha hb W
    (fun z _ => originW_initial hxy z (hu z 0 hz))
    hw (fun z _ t ht => (hc z t ht).1) hp
  let p (t : ℝ) := velocity (R * R) (freeEndsCorrection R L t) (W 0 t)
  have hW := time_slice (W := W) ha hw
  have hph := phase_cont (R := R) hl
  have hphase := hph.2
  have hvel : ContinuousOn p (Icc 0 b) := velocity_cont (F := R * R) (W := W 0) (C := freeEndsCorrection R L) hph.1 hW
  refine ⟨hphase.intervalIntegrable_of_Icc hb.le, X,Y,W,a,θ,φ,p,hxy,ha,
    fun z _ t ht => hc z t ht, htheta,hstart,fun z h => terminal_basis (θ := fun i => θ i z) (W := W z b)
      (hu z b (right_mem_Icc.mpr hb.le)) (hvec z h), h0,hbφ,he,
    hvel.intervalIntegrable_of_Icc hb.le,hφ,?_,?_⟩
  · refine wave_lift (L := L) (W := W 0) (X := X 0) (Y := Y 0) hr hs ?_ hφ (hc 0) (hu 0) he
    intro t ht
    simpa using (hxy 0).2.2 t ht
  · intro t ht
    exact velocity_diag (R * R) (freeEndsCorrection R L t) (W 0 t) (hermitian_corr hr (hs t ht)) (hc 0 t ht).1

end Speed

end Drum
end
