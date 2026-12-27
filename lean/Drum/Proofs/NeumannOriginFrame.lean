-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.NeumannOriginODE

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Matrix
noncomputable section
namespace Drum
open Classical

namespace Neumann
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {b : ℝ} {L : ℝ → Mat m} {X Y : ℝ → ℝ → Mat m}

private theorem origin_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E) {U V : ℝ → E} {U' V' : E} {t : ℝ}
    (hu : HasDerivAt U U' t) (hv : HasDerivAt V V' t) :
    HasDerivAt (fun s => B (U s) (V s)) (B U' (V t) + B (U t) V') t :=
  (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

private def trMul : Mat m →L[ℝ] Mat m →L[ℝ] Mat m :=
  originMul.comp
    (Matrix.transposeLinearEquiv (Fin m) (Fin m) ℝ ℝ).toLinearMap.toContinuousLinearMap

private theorem trMul_apply (A B : Mat m) : trMul A B = Aᵀ * B := rfl

/-- Product rule for the real transpose pairing. -/
theorem transpose_mul_deriv {U V : ℝ → Mat m} {U' V' : Mat m} {t : ℝ}
    (hu : HasDerivAt U U' t) (hv : HasDerivAt V V' t) :
    HasDerivAt (fun s => (U s)ᵀ * V s) (U'ᵀ * V t + (U t)ᵀ * V') t := by
  simpa only [trMul_apply] using! origin_bilinear trMul hu hv

/-- The conserved pairing of two families of solutions at a common parameter. -/
theorem origin_wronskian {P Q U V : ℝ → Mat m} {z : ℝ}
    (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (hp : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt P (Q t) t ∧
      HasDerivAt Q (-((L t + z • (1 : Mat m)) * P t)) t)
    (hu : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt U (V t) t ∧
      HasDerivAt V (-((L t + z • (1 : Mat m)) * U t)) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    (P t)ᵀ * V t - (Q t)ᵀ * U t = (P 0)ᵀ * V 0 - (Q 0)ᵀ * U 0 := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => (P r)ᵀ * V r - (Q r)ᵀ * U r)
      (0 : Mat m) s := by
    intro s hs'
    rw [uIcc_of_le ht.1] at hs'
    have hsb : s ∈ Icc (0 : ℝ) b := ⟨hs'.1, hs'.2.trans ht.2⟩
    obtain ⟨dp, dq⟩ := hp s hsb
    obtain ⟨du, dv⟩ := hu s hsb
    have d := (transpose_mul_deriv dp dv).sub (transpose_mul_deriv dq du)
    have hsym : (L s + z • (1 : Mat m))ᵀ = L s + z • (1 : Mat m) := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        (hs s hsb).isSymm.eq]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, hsym, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc, add_comm] at d
    simpa only [sub_self] using! d
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0 : Mat m)) hd (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hi
  exact sub_eq_zero.mp hi.symm

theorem origin_symm (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (he : Phase.Evolves L b X Y) (z : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    (X z t)ᵀ * Y z t = (Y z t)ᵀ * X z t := by
  obtain ⟨hx, hy, hd⟩ := he z
  have h := origin_wronskian hs hd hd ht
  rw [hx, hy, Matrix.transpose_zero, mul_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.mp h

theorem origin_rank (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (he : Phase.Evolves L b X Y) (z : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    (v : Fin m → ℝ) (hx : X z t *ᵥ v = 0) (hy : Y z t *ᵥ v = 0) : v = 0 := by
  obtain ⟨P, Q, _, _, hp⟩ := origin_pair hb hL 0 1
  obtain ⟨hp₀, hq₀, dp⟩ := hp z
  obtain ⟨hx₀, hy₀, dx⟩ := he z
  have h := origin_wronskian hs dx dp ht
  rw [hp₀, hq₀, hx₀, hy₀, Matrix.transpose_zero, Matrix.transpose_one, one_mul,
    zero_mul, sub_zero] at h
  have hv := congrArg (fun A : Mat m => Aᵀ *ᵥ v) h
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hx, hy,
    Matrix.mulVec_zero, sub_zero, Matrix.one_mulVec] at hv
  exact hv.symm

variable {R : Mat m}

private theorem real_norm_pos {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [Matrix.one_mulVec, star_trivial] using
    (Matrix.PosDef.one (n := Fin m) (R := ℝ)).dotProduct_mulVec_pos hv

private theorem real_norm_nonneg (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := by
  by_cases h : v = 0
  · simp [h]
  · exact (real_norm_pos h).le

private theorem gram_pos {A B : Mat m}
    (hr : ∀ v : Fin m → ℝ, A *ᵥ v = 0 → B *ᵥ v = 0 → v = 0) :
    (Aᵀ * A + Bᵀ * B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_conjTranspose_mul_self A).add
        (Matrix.isHermitian_conjTranspose_mul_self B)
  intro v hv
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  by_cases ha : A *ᵥ v = 0
  · exact add_pos_of_nonneg_of_pos (real_norm_nonneg _)
      (real_norm_pos fun h => hv (hr v ha h))
  exact add_pos_of_pos_of_nonneg (real_norm_pos ha) (real_norm_nonneg _)

/-- The rescaling does not change the position-momentum pairing. -/
theorem origin_rescale (hR : R.PosDef) (U V : Mat m) :
    (R⁻¹ * V)ᵀ * (R * U) = Vᵀ * U ∧ (R * U)ᵀ * (R⁻¹ * V) = Uᵀ * V := by
  have hr := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  constructor
  · rw [Matrix.transpose_mul, hR.isHermitian.inv.isSymm.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc R⁻¹, Matrix.nonsing_inv_mul _ hr, one_mul]
  · rw [Matrix.transpose_mul, hR.isHermitian.isSymm.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hr, one_mul]

private theorem origin_gram (hR : R.PosDef) (hb : 0 < b)
    (hL : ContinuousOn L (Icc 0 b)) (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (he : Phase.Evolves L b X Y) (z : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    let A := R⁻¹ * Y z t
    let B := R * X z t
    Aᵀ * B = Bᵀ * A ∧ (Aᵀ * A + Bᵀ * B).PosDef := by
  dsimp only
  obtain ⟨hab, hba⟩ := origin_rescale hR (X z t) (Y z t)
  refine ⟨hab.trans ((origin_symm hs he z ht).symm.trans hba.symm), gram_pos ?_⟩
  intro v hy hx
  rw [← Matrix.mulVec_mulVec] at hx hy
  apply origin_rank hb hL hs he z ht v
  · apply hR.mulVec_injective
    rw [hx, Matrix.mulVec_zero]
  · have h := congrArg (R *ᵥ ·) hy
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R
      ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.one_mulVec, Matrix.mulVec_zero] at h

private theorem lift_transpose (A : Mat m) :
    (Phase.liftMat A)ᴴ = Phase.liftMat Aᵀ := by
  ext i j
  simp [Phase.liftMat]

private theorem lift_mul (A B : Mat m) :
    Phase.liftMat (A * B) = Phase.liftMat A * Phase.liftMat B :=
  map_mul (Complex.ofRealHom.mapMatrix (m := Fin m)) A B

private theorem lift_add (A B : Mat m) :
    Phase.liftMat (A + B) = Phase.liftMat A + Phase.liftMat B :=
  map_add (Complex.ofRealHom.mapMatrix (m := Fin m)) A B

private theorem wave_gram {A B : Mat m} (hab : Aᵀ * B = Bᵀ * A)
    {s : ℂ} (hstar : star s = -s) (hunit : star s * s = 1) :
    (Phase.liftMat A + s • Phase.liftMat B)ᴴ * (Phase.liftMat A + s • Phase.liftMat B)
      = Phase.liftMat (Aᵀ * A + Bᵀ * B) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, lift_transpose,
    lift_transpose, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, smul_smul, hunit, one_smul, hstar, neg_smul,
    ← lift_mul, ← lift_mul, ← lift_mul, ← lift_mul, hab, lift_add]
  abel

private theorem quotient_unitary {M P : Phase.CMat m} (h : IsUnit M)
    (he : Pᴴ * P = Mᴴ * M) :
    (P * M⁻¹)ᴴ * (P * M⁻¹) = 1 ∧ P * M⁻¹ * M = P := by
  have hi := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp h)
  have hj := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h)
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ,
      he, Matrix.mul_assoc Mᴴ, hj, mul_one, ← Matrix.conjTranspose_mul, hj,
      Matrix.conjTranspose_one]
  · rw [Matrix.mul_assoc, hi, mul_one]

/-- The unitary in the real fundamental coordinates, defined on the entire
parameter plane. Its properties are asserted on the evolution interval. -/
def originW (R : Mat m) (X Y : ℝ → ℝ → Mat m) (z t : ℝ) : Phase.CMat m :=
  Phase.waveCoord R (X z t) (Y z t) Complex.I *
    (Phase.waveCoord R (X z t) (Y z t) (-Complex.I))⁻¹

theorem origin_cayley (hR : R.PosDef) (hb : 0 < b)
    (hL : ContinuousOn L (Icc 0 b)) (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (he : Phase.Evolves L b X Y) (z : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    IsUnit (Phase.waveCoord R (X z t) (Y z t) (-Complex.I)) ∧
    Phase.Cayley R (X z t) (Y z t) (originW R X Y z t) := by
  obtain ⟨hab, hg⟩ := origin_gram hR hb hL hs he z ht
  have hm := wave_gram hab (s := -Complex.I) (by simp) (by simp)
  have hp := wave_gram hab (s := Complex.I) (by simp) (by simp)
  have hi : IsUnit (Phase.waveCoord R (X z t) (Y z t) (-Complex.I)) := by
    apply isUnit_of_mul_isUnit_right (x :=
      (Phase.waveCoord R (X z t) (Y z t) (-Complex.I))ᴴ)
    unfold Phase.waveCoord
    rw [hm]
    exact hg.isUnit.map (Complex.ofRealHom.mapMatrix (m := Fin m))
  exact ⟨hi, quotient_unitary hi (hp.trans hm.symm)⟩

end Neumann
end Drum
end
