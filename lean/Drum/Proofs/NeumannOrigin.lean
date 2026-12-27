-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.NeumannOriginFrame

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Matrix
noncomputable section
namespace Drum
open Classical

namespace Neumann
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {b : ℝ} {L : ℝ → Mat m} {X Y : ℝ → ℝ → Mat m}

variable {R : Mat m}

/-- Differential form of the energy identity for a single real initial vector. -/
theorem origin_energy_deriv (he : Phase.Evolves L b X Y) (z : ℝ) (v : Fin m → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    let u := fun s => act v (X z s)
    let p := fun s => act v (Y z s)
    HasDerivAt (fun s => ⟪p s, u s⟫)
      (‖p t‖ ^ 2 - (⟪op (L t) (u t), u t⟫ + z * ‖u t‖ ^ 2)) t := by
  intro u p
  obtain ⟨dx, dy⟩ := (he z).2.2 t ht
  have du : HasDerivAt u (p t) t := act_deriv dx v
  have dp : HasDerivAt p (-(op (L t) (u t) + z • u t)) t := by
    change HasDerivAt (fun s => act v (Y z s))
      (-((L t).toEuclideanLin (act v (X z t)) + z • act v (X z t))) t
    simpa only [act_apply, Matrix.toEuclideanLin, map_neg, LinearMap.neg_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add, map_smul,
      Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      using act_deriv dy v
  have d := dp.inner ℝ du
  rwa [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sub_eq_add_neg] at d

private theorem origin_potential_bound {A : Mat m} {K : ℝ} (h : ‖op A‖ ≤ K)
    (u : Euc m) : ⟪op A u, u⟫ ≤ K * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖op A u‖ * ‖u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ K * ‖u‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (((op A).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)

/-- Below a uniform negative spectral threshold, the real pairing is
strictly positive for every nonzero initial vector at every positive time. -/
theorem origin_energy (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian) (he : Phase.Evolves L b X Y)
    {K z : ℝ} (hK : ∀ t ∈ Icc (0 : ℝ) b, ‖op (L t)‖ ≤ K) (hz : z < -K)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < ⟪act v (Y z t), act v (X z t)⟫ := by
  let f := fun s => ⟪act v (Y z s), act v (X z s)⟫
  have hmono : StrictMonoOn f (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s hs => (origin_energy_deriv he z v hs).continuousAt.continuousWithinAt
    intro s hsi
    have hsb := interior_subset hsi
    unfold f
    rw [(origin_energy_deriv he z v hsb).deriv]
    dsimp only
    by_cases hx : act v (X z s) = 0
    · have hy : act v (Y z s) ≠ 0 := by
        intro hy
        exact hv (origin_rank hb hL hs he z hsb v
          (congrArg WithLp.ofLp hx) (congrArg WithLp.ofLp hy))
      rw [hx, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
        add_zero, sub_zero]
      exact pow_pos (norm_pos_iff.mpr hy) 2
    · have hpos := pow_pos (norm_pos_iff.mpr hx) 2
      have hneg := mul_lt_mul_of_pos_right hz hpos
      linarith only [hneg, origin_potential_bound (hK s hsb) (act v (X z s)),
        sq_nonneg ‖act v (Y z s)‖]
  have h := hmono (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
    (show t ∈ Icc (0 : ℝ) b from ⟨ht.1.le, ht.2⟩) ht.1
  have hzero : f 0 = 0 := by simp [f, (he z).2.1]
  rwa [hzero] at h

/-- Imaginary part of the Hermitian pairing on complex vectors. -/
private def imagPair (u v : Phase.CVec m) : ℝ :=
  ∑ i, (star (u i) * v i).im

private theorem imag_pair_scalar (w : Phase.CVec m) (c : ℂ)
    (h : 0 < imagPair w (c • w)) : 0 < c.im := by
  by_contra! hc
  apply h.not_ge
  unfold imagPair
  apply Finset.sum_nonpos
  intro i _
  have e : (star (w i) * (c • w) i).im =
      c.im * ((w i).re ^ 2 + (w i).im ^ 2) := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg hc (by positivity)

private theorem wave_im_scalar (p u : ℂ) :
    (star (p + -Complex.I * u) * (p + Complex.I * u)).im =
      2 * (p.re * u.re + p.im * u.im) := by
  simp [Complex.mul_im, Complex.mul_re]
  ring

private theorem lift_apply_re (A : Mat m) (v : Phase.CVec m) (i : Fin m) :
    ((Phase.liftMat A *ᵥ v) i).re = (A *ᵥ fun j => (v j).re) i := by
  simp [Phase.liftMat, Matrix.mulVec, dotProduct, Complex.re_sum]

private theorem lift_apply_im (A : Mat m) (v : Phase.CVec m) (i : Fin m) :
    ((Phase.liftMat A *ᵥ v) i).im = (A *ᵥ fun j => (v j).im) i := by
  simp [Phase.liftMat, Matrix.mulVec, dotProduct, Complex.im_sum]

private theorem pairing_rescale (hR : R.PosDef) (U V : Mat m) (v : Fin m → ℝ) :
    ((R⁻¹ * V) *ᵥ v) ⬝ᵥ ((R * U) *ᵥ v) = ⟪act v V, act v U⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change _ = (U *ᵥ v) ⬝ᵥ (V *ᵥ v)
  have hh (A B : Mat m) :
      (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ ((Aᵀ * B) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  rw [dotProduct_comm, hh, (origin_rescale hR U V).2, ← hh]

/-- The imaginary pairing of negative with positive wave coordinates is twice
the sum of the real energies of the two initial vectors. -/
private theorem wave_im (hR : R.PosDef) (U V : Mat m) (v : Phase.CVec m) :
    let vr := fun j => (v j).re
    let vi := fun j => (v j).im
    imagPair (Phase.waveCoord R U V (-Complex.I) *ᵥ v)
      (Phase.waveCoord R U V Complex.I *ᵥ v) =
      2 * (⟪act vr V, act vr U⟫ + ⟪act vi V, act vi U⟫) := by
  intro vr vi
  rw [← pairing_rescale hR U V vr, ← pairing_rescale hR U V vi]
  simp only [imagPair, Phase.waveCoord, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, wave_im_scalar, lift_apply_re, lift_apply_im,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  rfl

private theorem terminal_im (hR : R.PosDef) {U V : Mat m} {W : Phase.CMat m}
    (hc : Phase.Cayley R U V W)
    (hi : IsUnit (Phase.waveCoord R U V (-Complex.I)))
    (hp : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < ⟪act v V, act v U⟫)
    {w : Phase.CVec m} (hw : w ≠ 0) {c : ℂ} (h : W *ᵥ w = c • w) : 0 < c.im := by
  obtain ⟨v, hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hi) w
  have hpair : imagPair w (c • w) =
      2 * (⟪act (fun i => (v i).re) V, act (fun i => (v i).re) U⟫ +
        ⟪act (fun i => (v i).im) V, act (fun i => (v i).im) U⟫) := by
    rw [← h, ← hv, Matrix.mulVec_mulVec, hc.2]
    exact wave_im hR U V v
  apply imag_pair_scalar w c
  rw [hpair]
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  have hn (u : Fin m → ℝ) : 0 ≤ ⟪act u V, act u U⟫ := by
    by_cases hu : u = 0
    · simp [hu]
    exact (hp u hu).le
  by_cases hr : (fun i => (v i).re) = 0
  · refine add_pos_of_nonneg_of_pos (hn _) (hp _ ?_)
    intro him
    have hz : v = 0 := by
      funext i
      exact Complex.ext (congrFun hr i) (congrFun him i)
    apply hw
    rw [← hv, hz, Matrix.mulVec_zero]
  exact add_pos_of_pos_of_nonneg (hp _ hr) (hn _)

/-- Every eigenvalue at any sufficiently negative parameter has strictly
positive imaginary part, simultaneously for all positive times in the interval. -/
theorem origin_im_pos (hR : R.PosDef) (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian) (he : Phase.Evolves L b X Y)
    {K z : ℝ} (hK : ∀ t ∈ Icc (0 : ℝ) b, ‖op (L t)‖ ≤ K) (hz : z < -K)
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) b) (w : Fin m → ℂ) (hw : w ≠ 0)
    (c : ℂ) (h : originW R X Y z t *ᵥ w = c • w) : 0 < c.im := by
  obtain ⟨hi, hc⟩ := origin_cayley hR hb hL hs he z (t := t) ⟨ht.1.le, ht.2⟩
  exact terminal_im hR hc hi (fun _ hv => origin_energy hb hL hs he hK hz ht hv) hw h

theorem origin_negative (hR : R.PosDef) (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian) (he : Phase.Evolves L b X Y) :
    ∃ a : ℝ, a < 0 ∧ ∀ t ∈ Ioc (0 : ℝ) b, ∀ w : Fin m → ℂ, w ≠ 0 → ∀ c : ℂ,
      originW R X Y a t *ᵥ w = c • w → 0 < c.im := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (op.continuous.comp_continuousOn hL)
  obtain ⟨a, ha⟩ := exists_lt (min 0 (-K))
  exact ⟨a, (lt_min_iff.mp ha).1, origin_im_pos hR hb hL hs he hK (lt_min_iff.mp ha).2⟩

/-- Neumann fundamental solution, unitary coordinates, and the initial
upper-semicircle condition for varying the spectral parameter. -/
theorem exists_origin (hR : R.PosDef) (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian) :
    ∃ X Y : ℝ → ℝ → Mat m, Phase.Evolves L b X Y ∧
      ContinuousOn (fun zt : ℝ × ℝ => X zt.1 zt.2) (univ ×ˢ Icc 0 b) ∧
      ContinuousOn (fun zt : ℝ × ℝ => Y zt.1 zt.2) (univ ×ˢ Icc 0 b) ∧
      (∀ z : ℝ, ∀ t ∈ Icc (0 : ℝ) b,
        IsUnit (Phase.waveCoord R (X z t) (Y z t) (-Complex.I))) ∧
      (∀ z : ℝ, ∀ t ∈ Icc (0 : ℝ) b,
        Phase.Cayley R (X z t) (Y z t) (originW R X Y z t)) ∧
      ∃ a : ℝ, a < 0 ∧ ∀ t ∈ Ioc (0 : ℝ) b, ∀ w : Fin m → ℂ, w ≠ 0 → ∀ c : ℂ,
        originW R X Y a t *ᵥ w = c • w → 0 < c.im := by
  obtain ⟨X, Y, he, hx, hy⟩ := exists_evolves hb hL
  exact ⟨X, Y, he, hx, hy, fun z _ ht => (origin_cayley hR hb hL hs he z ht).1,
    fun z _ ht => (origin_cayley hR hb hL hs he z ht).2,
    origin_negative hR hb hL hs he⟩

/-- Joint continuity passes from the frame to the unitary coordinates. -/
theorem originW_continuousOn
    (hx : ContinuousOn (fun zt : ℝ × ℝ => X zt.1 zt.2) (univ ×ˢ Icc 0 b))
    (hy : ContinuousOn (fun zt : ℝ × ℝ => Y zt.1 zt.2) (univ ×ˢ Icc 0 b))
    (hi : ∀ z : ℝ, ∀ t ∈ Icc (0 : ℝ) b,
      IsUnit (Phase.waveCoord R (X z t) (Y z t) (-Complex.I))) :
    ContinuousOn (fun zt : ℝ × ℝ => originW R X Y zt.1 zt.2) (univ ×ˢ Icc 0 b) := by
  have hl : Continuous (Phase.liftMat (m := m)) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have h (s : ℂ) : ContinuousOn
      (fun p : ℝ × ℝ => Phase.waveCoord R (X p.1 p.2) (Y p.1 p.2) s)
      (univ ×ˢ Icc 0 b) :=
    (hl.comp_continuousOn ((continuousOn_const (c := R⁻¹)).mul hy)).add
      ((hl.comp_continuousOn ((continuousOn_const (c := R)).mul hx)).const_smul s)
  intro p hp
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hi p.1 p.2 hp.2)
  have hinv : ContinuousAt Ring.inverse
      (Phase.waveCoord R (X p.1 p.2) (Y p.1 p.2) (-Complex.I)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  exact (h Complex.I p hp).mul
    ((continuousAt_matrix_inv _ hinv).comp_continuousWithinAt_of_eq (h (-Complex.I) p hp) rfl)

/-- Initial value at the free left endpoint. -/
theorem originW_initial (he : Phase.Evolves L b X Y) (z : ℝ)
    (hi : IsUnit (Phase.waveCoord R (X z 0) (Y z 0) (-Complex.I))) :
    originW R X Y z 0 = -1 := by
  have h : Phase.waveCoord R (X z 0) (Y z 0) Complex.I =
      -Phase.waveCoord R (X z 0) (Y z 0) (-Complex.I) := by
    simp [Phase.waveCoord, (he z).2.1, Phase.liftMat]
  unfold originW
  rw [h, neg_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hi)]

end Neumann
end Drum
end
