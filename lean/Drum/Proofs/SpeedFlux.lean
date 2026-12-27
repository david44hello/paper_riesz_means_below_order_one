-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.SpeedDiag
public import Drum.Proofs.SpeedDet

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


/-- The logarithmic derivatives of the two coordinates, acting on the left. -/
def plusRate (F C : Mat m) (W : CMat m) :=
  I • liftMat F + (I/2) • (liftMat C * (1-Wᴴ))
def minusRate (F C : Mat m) (W : CMat m) :=
  (-I) • liftMat F + (I/2) • (liftMat C * (W-1))

lemma velocity_eq {C : Mat m} (hc : C.IsHermitian) (F : Mat m) (W : CMat m) :
    ((plusRate F C W).trace - (minusRate F C W).trace).im / 2 = velocity F C W := by
  have he : (liftMat C * Wᴴ).trace = star (liftMat C * W).trace := by
    have hC : (liftMat C)ᴴ = liftMat C := by
      rw [← lift_transpose, ← conjTranspose_eq_transpose_of_trivial, hc.eq]
    rw [← trace_conjTranspose, conjTranspose_mul, hC, trace_mul_comm]
  simp only [plusRate, minusRate, velocity, mul_sub, mul_one, trace_add, trace_sub,
    trace_smul, smul_eq_mul, he, lift_trace, div_eq_mul_inv, Complex.star_def]
  norm_num [Complex.mul_im, Complex.mul_re]
  ring

def applyCoord (R : Mat m) (c : ℂ) : Mat m × Mat m →L[ℝ] CMat m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => waveCoord R q.1 q.2 c
    map_add' := by
      rintro ⟨x,y⟩ ⟨x',y'⟩
      simp only [Prod.fst_add, Prod.snd_add, waveCoord, mul_add]
      have h (A B : Mat m) : liftMat (A + B) = liftMat A + liftMat B := by
        ext i j
        simp [liftMat]
      rw [h, h, smul_add]
      abel
    map_smul' := by
      rintro s ⟨x,y⟩
      simp only [Prod.smul_fst, Prod.smul_snd, waveCoord, mul_smul_comm,
        RingHom.id_apply]
      have h (A : Mat m) : liftMat (s • A) = s • liftMat A := by
        ext i j
        simp [liftMat, Complex.real_smul]
      rw [h, h, smul_add, smul_comm c] }

lemma coord_deriv {R : Mat m} {c : ℂ} {X Y : ℝ → Mat m} {t : ℝ} {L : Mat m}
    (hx : HasDerivAt X (Y t) t) (hy : HasDerivAt Y (-(L * X t)) t) :
    HasDerivAt (fun s => waveCoord R (X s) (Y s) c)
      (waveCoord R (Y t) (-(L * X t)) c) t :=
  (applyCoord R c).hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)

lemma evolve_wave {R : Mat m} (hr : R.PosDef) (L X Y : Mat m) (c : ℂ)
    (hi : c * c = -1) :
    waveCoord R Y (-(L * X)) c =
      c • (liftMat (R * R) * waveCoord R X Y c) +
        (I/2) • (liftMat (R⁻¹ * (L - (R * R) * (R * R)) * R⁻¹) *
          (waveCoord R X Y I - waveCoord R X Y (-I))) := by
  have hu := (isUnit_iff_isUnit_det _).mp hr.isUnit
  have h1 : R * R * (R⁻¹ * Y) = R * Y := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R R, mul_nonsing_inv _ hu, mul_one]
  have h2 : R⁻¹ * (L - R * R * (R * R)) * R⁻¹ * (R * X) =
      R⁻¹ * (L * X) - R * R * (R * X) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ R⁻¹ R, nonsing_inv_mul _ hu, mul_one,
      mul_sub, sub_mul, ← Matrix.mul_assoc R⁻¹ (R * R), ← Matrix.mul_assoc R⁻¹ R,
      nonsing_inv_mul _ hu, one_mul]
    simp only [Matrix.mul_assoc]
  have h3 : liftMat (R⁻¹ * (-(L * X))) = -liftMat (R⁻¹ * (L * X)) := by
    rw [mul_neg]
    ext i j
    simp [liftMat]
  have h4 (A B : Mat m) : liftMat (A - B) = liftMat A - liftMat B := by
    ext i j
    simp [liftMat]
  unfold waveCoord
  rw [add_sub_add_left_eq_sub, neg_smul, sub_neg_eq_add, mul_add, mul_add,
    mul_smul_comm, mul_smul_comm, ← lift_mul, ← lift_mul, ← lift_mul,
    h1, h2, h3, h4, smul_add, smul_smul, hi, neg_smul, one_smul, smul_add,
    smul_smul, show I / 2 * I = -(2:ℂ)⁻¹ by rw [div_mul_eq_mul_div, I_mul_I]; ring]
  module

lemma factors {R L X Y : Mat m} {W : CMat m} (hr : R.PosDef)
    (hw : Cayley R X Y W) :
    let C := R⁻¹ * (L - R * R * (R * R)) * R⁻¹
    waveCoord R Y (-(L * X)) I = plusRate (R * R) C W * waveCoord R X Y I ∧
    waveCoord R Y (-(L * X)) (-I) = minusRate (R * R) C W * waveCoord R X Y (-I) := by
  have he : Wᴴ * waveCoord R X Y I = waveCoord R X Y (-I) := by
    rw [← hw.2, ← Matrix.mul_assoc, hw.1, one_mul]
  constructor
  · rw [evolve_wave hr L X Y I I_mul_I, plusRate, add_mul, smul_mul_assoc,
      smul_mul_assoc, Matrix.mul_assoc _ (1-Wᴴ), sub_mul 1 Wᴴ, one_mul, he]
  · rw [evolve_wave hr L X Y (-I) (by simp), minusRate, add_mul, smul_mul_assoc,
      smul_mul_assoc, Matrix.mul_assoc _ (W-1), sub_mul W 1, one_mul, hw.2]

end Speed

end Drum
end
