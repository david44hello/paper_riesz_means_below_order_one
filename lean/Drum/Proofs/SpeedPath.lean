-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SpeedFlux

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


theorem quotient_rate {A B : ℝ → CMat m} {M N : CMat m} {t : ℝ}
    (ha : IsUnit (A t)) (hb : IsUnit (B t))
    (hA : HasDerivAt A (M * A t) t) (hB : HasDerivAt B (N * B t) t) :
    HasDerivAt (fun s => (A s).det / (B s).det)
      ((A t).det / (B t).det * (M.trace - N.trace)) t := by
  have hx := det_rate hA ha
  have hy := det_rate hB hb
  have h := (Matrix.isUnit_iff_isUnit_det _).mp hb
  rw [Matrix.mul_assoc, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha), mul_one] at hx
  rw [Matrix.mul_assoc, mul_nonsing_inv _ h, mul_one] at hy
  refine (hx.div hy h.ne_zero).congr_deriv ?_
  have hn := h.ne_zero
  field_simp

lemma unitary_isUnit {W : CMat m} (h : Wᴴ * W = 1) : IsUnit W :=
  ⟨⟨W,Wᴴ,mul_eq_one_comm.mp h,h⟩, rfl⟩

theorem wave_lift {b : ℝ} {X Y : ℝ → Mat m} {R : Mat m} {L : ℝ → Mat m}
    {W : ℝ → CMat m} {φ : ℝ → ℝ}
    (hr : R.PosDef) (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (hxy : ∀ t ∈ Icc 0 b,
      HasDerivAt X (Y t) t ∧ HasDerivAt Y (-(L t * X t)) t)
    (hc : ContinuousOn φ (Icc 0 b))
    (hw : ∀ t ∈ Icc 0 b, Cayley R (X t) (Y t) (W t))
    (hu : ∀ t ∈ Icc 0 b, IsUnit (waveCoord R (X t) (Y t) (-I)))
    (he : ∀ t ∈ Icc 0 b, Complex.exp ((2 * φ t : ℝ) * I) = (W t).det)
    (t : ℝ) (ht : t ∈ Ioo 0 b) :
    HasDerivAt φ (velocity (R * R) (freeEndsCorrection R L t) (W t)) t := by
  let A (s : ℝ) := waveCoord R (X s) (Y s) I
  let B (s : ℝ) := waveCoord R (X s) (Y s) (-I)
  have ht' : t ∈ Icc 0 b := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  have hA : IsUnit (A t) := by
    unfold A
    rw [← (hw t ht').2]
    exact (unitary_isUnit (hw t ht').1).mul (hu t ht')
  have h := factors (L := L t) hr (hw t ht')
  have hp := coord_deriv (R := R) (c := I) (hxy t ht').1 (hxy t ht').2
  have hm := coord_deriv (R := R) (c := -I) (hxy t ht').1 (hxy t ht').2
  rw [h.1] at hp
  rw [h.2] at hm
  rw [freeEndsCorrection, ← velocity_eq (hermitian_corr hr (hs t ht'))]
  refine lift_rate (f := fun s => (A s).det / (B s).det) (hc.continuousAt hn)
    ?_ (quotient_rate hA (hu t ht') hp hm)
  filter_upwards [hn] with s hs'
  change Complex.exp _ = (A s).det / (B s).det
  unfold A B
  rw [he s hs', eq_div_iff ((isUnit_iff_isUnit_det _).mp (hu s hs')).ne_zero,
    ← Matrix.det_mul, (hw s hs').2]

end Speed

end Drum
end
