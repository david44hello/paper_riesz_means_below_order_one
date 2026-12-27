-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Matrix
noncomputable section
namespace Drum
open Classical

namespace Neumann
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {b : ℝ} {L : ℝ → Mat m} {X Y : ℝ → ℝ → Mat m}

/-! The real initial data and the complex crossing space have the same dimension. -/

abbrev Initial (A : Mat m) := LinearMap.ker A.mulVecLin

private theorem split_kernel (A : Mat m) (w : Phase.CVec m) :
    w ∈ LinearMap.ker (Phase.liftMat A).mulVecLin ↔
      (fun i => (w i).re) ∈ Initial A ∧ (fun i => (w i).im) ∈ Initial A := by
  simp only [Initial, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
    Complex.ext_iff, Phase.liftMat, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, add_zero,
    forall_and]

private def splitEquiv (A : Mat m) :
    LinearMap.ker (Phase.liftMat A).mulVecLin ≃ₗ[ℝ] Initial A × Initial A where
  toFun w := (⟨_, ((split_kernel A w).mp w.property).1⟩,
    ⟨_, ((split_kernel A w).mp w.property).2⟩)
  invFun p := ⟨fun i => ⟨p.1.val i, p.2.val i⟩, (split_kernel A _).mpr
    ⟨p.1.property, p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r w := by
    ext i <;> simp

theorem nullity_eq {R : Mat m} (hR : R.PosDef) (A : Mat m) :
    Phase.nullity R A = Module.finrank ℝ (Initial A) := by
  have hker : Initial (R⁻¹ * A) = Initial A := by
    ext v
    simp only [Initial, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have e := congrArg (R *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R
        ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.one_mulVec, Matrix.mulVec_zero] at e
    · intro h
      rw [h, Matrix.mulVec_zero]
  have e := (splitEquiv (R⁻¹ * A)).finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
    Module.finrank_prod, hker] at e
  unfold Phase.nullity
  omega

/-- Evaluation of a fundamental matrix on fixed initial data. -/
def act (v : Fin m → ℝ) : Mat m →L[ℝ] Euc m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.toEuclideanLin (WithLp.toLp 2 v)
      map_add' := by intros; simp
      map_smul' := by intros; simp }

@[simp] lemma act_apply (v : Fin m → ℝ) (A : Mat m) :
    act v A = A.toEuclideanLin (WithLp.toLp 2 v) := rfl

lemma act_deriv {A : ℝ → Mat m} {B : Mat m} {t : ℝ}
    (h : HasDerivAt A B t) (v : Fin m → ℝ) :
    HasDerivAt (fun s => act v (A s)) (act v B) t :=
  (act v).hasFDerivAt.comp_hasDerivAt t h

/-- Integrate the continuous extension of the momentum. On a Neumann
mode this produces a constant extension at both ends. -/
def path (hb : 0 < b) (Y : ℝ → ℝ → Mat m) (z : ℝ) (v : Fin m → ℝ) (t : ℝ) : Euc m :=
  WithLp.toLp 2 v + ∫ s in (0 : ℝ)..t, act v (Y z (projIcc 0 b hb.le s))

theorem path_spec (hb : 0 < b) (e : Phase.Evolves L b X Y) (z : ℝ) (v : Fin m → ℝ) :
    ContDiff ℝ 1 (path hb Y z v) ∧
    ∀ t ∈ Icc (0 : ℝ) b, path hb Y z v t = act v (X z t) ∧
      deriv (path hb Y z v) t = act v (Y z t) := by
  let p := fun s : ℝ => act v (Y z (projIcc 0 b hb.le s))
  have hc : ContinuousOn (Y z) (Icc (0 : ℝ) b) :=
    fun t ht => ((e z).2.2 t ht).2.continuousAt.continuousWithinAt
  have hp : Continuous p :=
    (act v).continuous.comp ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc)
  have hd (t : ℝ) : HasDerivAt (path hb Y z v) (p t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 t)
      hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩, ?_⟩
  · rwa [show deriv (path hb Y z v) = p by funext t; exact (hd t).deriv]
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : p t = act v (Y z t) := by
    simp [p, projIcc_of_mem _ ht]
  intro t ht
  refine ⟨?_, (hd t).deriv.trans (he t ht)⟩
  have hx : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r => act v (X z r)) (p s) s := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans ht.2⟩
    rw [he s hs']
    exact act_deriv ((e z).2.2 s hs').1 v
  change WithLp.toLp 2 v + (∫ s in (0 : ℝ)..t, p s) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hx (hp.intervalIntegrable _ _), (e z).1]
  simp [Matrix.toEuclideanLin]

/-- The potential as a continuous linear operator on Euclidean space. -/
def op : Mat m →L[ℝ] Euc m →L[ℝ] Euc m :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

lemma potential_eq (A : Mat m) (x : Euc m) :
    (∑ i, ∑ j, x i * A i j * x j) = ⟪op A x, x⟫ := by
  change _ = ⟪Matrix.toLpLin 2 2 A x, x⟫
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

def massPair (b : ℝ) (u v : ℝ → Euc m) : ℝ := ∫ t in (0 : ℝ)..b, ⟪u t, v t⟫

def density (L : ℝ → Mat m) (u v : ℝ → Euc m) (t : ℝ) : ℝ :=
  ⟪deriv u t, deriv v t⟫ - ⟪op (L t) (u t), v t⟫

def pair (b : ℝ) (L : ℝ → Mat m) (u v : ℝ → Euc m) : ℝ :=
  ∫ t in (0 : ℝ)..b, density L u v t

theorem freeForm_eq (u : ℝ → Euc m) : freeForm b L u = pair b L u u := by
  simp only [freeForm, pair, density, potential_eq, real_inner_self_eq_norm_sq]

variable {u v : ℝ → Euc m} {z w : ℝ}

lemma mass_comm (b : ℝ) (u v : ℝ → Euc m) : massPair b u v = massPair b v u := by
  exact intervalIntegral.integral_congr fun _ _ => real_inner_comm _ _

lemma pair_comm (hb : 0 < b) (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (u v : ℝ → Euc m) : pair b L u v = pair b L v u := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb.le] at ht
  have he : ⟪op (L t) (u t), v t⟫ = ⟪u t, op (L t) (v t)⟫ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hs t ht)) _ _
  unfold density
  rw [he, real_inner_comm (u t), real_inner_comm (deriv u t)]

lemma density_int (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    IntervalIntegrable (density L u v) volume 0 b := by
  have du := (contDiff_one_iff_deriv.mp hu).2
  have dv := (contDiff_one_iff_deriv.mp hv).2
  exact ContinuousOn.intervalIntegrable_of_Icc hb.le
    ((du.inner dv).continuousOn.sub (((op.continuous.comp_continuousOn hL).clm_apply
      hu.continuous.continuousOn).inner hv.continuous.continuousOn))

structure Mode (b : ℝ) (L : ℝ → Mat m) (z : ℝ) (u : ℝ → Euc m) : Prop where
  smooth : ContDiff ℝ 1 u
  weak : ∀ v : ℝ → Euc m, ContDiff ℝ 1 v → pair b L u v = z * massPair b u v

/-- Integrating the derivative of the momentum paired with an arbitrary
test path gives the weak equation with no boundary terms. -/
theorem path_mode (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (e : Phase.Evolves L b X Y) (z : ℝ) (v : Initial (Y z b)) :
    Mode b L z (path hb Y z v.val) := by
  let u := path hb Y z v.val
  let p := fun t => act v.val (Y z t)
  obtain ⟨hu, hx⟩ := path_spec hb e z v.val
  refine ⟨hu, fun g hg => ?_⟩
  have hd : ∀ t ∈ uIcc (0 : ℝ) b, HasDerivAt (fun s => ⟪p s, g s⟫)
      (density L u g t - z * ⟪u t, g t⟫) t := by
    intro t ht
    rw [uIcc_of_le hb.le] at ht
    have dp : HasDerivAt p (-(op (L t) (u t) + z • u t)) t := by
      have hp := act_deriv ((e z).2.2 t ht).2 v.val
      change HasDerivAt p _ _ at hp
      rw [show u t = _ from (hx t ht).1]
      change HasDerivAt p (-((L t).toEuclideanLin _ + z • _)) t
      simpa only [act_apply, Matrix.toEuclideanLin, map_neg, LinearMap.neg_apply,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add, map_smul,
        Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] using hp
    have d := dp.inner ℝ ((hg.differentiable one_ne_zero t).hasDerivAt)
    unfold density
    rw [show deriv u t = p t from (hx t ht).2]
    rw [inner_neg_left, inner_add_left, real_inner_smul_left] at d
    convert d using 1
    ring
  have h0 : p 0 = 0 := by simp [p, (e z).2.1]
  have hb' : p b = 0 := by
    change WithLp.toLp 2 ((Y z b) *ᵥ v.val) = (0 : Euc m)
    rw [show (Y z b) *ᵥ v.val = 0 from v.property]
    rfl
  have h1 := density_int hb hL hu hg
  have h2 := (hu.continuous.inner (𝕜 := ℝ) hg.continuous).intervalIntegrable 0 b (μ := volume)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.sub (h2.const_mul z))
  rw [intervalIntegral.integral_sub h1 (h2.const_mul z), intervalIntegral.integral_const_mul,
    hb', h0, inner_zero_left, inner_zero_left, sub_zero] at hi
  exact sub_eq_zero.mp hi

theorem Mode.orthogonal (hb : 0 < b) (hs : ∀ t ∈ Icc 0 b, (L t).IsHermitian)
    (hu : Mode b L z u) (hv : Mode b L w v) (hne : z ≠ w) :
    massPair b u v = 0 := by
  have h := pair_comm hb hs u v
  rw [hu.weak v hv.smooth, hv.weak u hu.smooth, mass_comm b v u] at h
  exact (mul_eq_zero.mp (show (z - w) * massPair b u v = 0 by rw [sub_mul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

/-- Choose coordinates after changing the scalar product on the space
of initial conditions to the integrated mass of the solutions. -/
private theorem choose_basis {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (M : E → E → ℝ) (hs : ∀ x y, M x y = M y x)
    (ha : ∀ x y z, M (x + y) z = M x z + M y z)
    (hc : ∀ (x y : E) (r : ℝ), M (r • x) y = r * M x y)
    (hn : ∀ x, 0 ≤ M x x) (hd : ∀ x, M x x = 0 → x = 0) :
    ∃ f : Fin (Module.finrank ℝ E) → E,
      ∀ i j, M (f i) (f j) = if i = j then 1 else 0 := by
  let c : InnerProductSpace.Core ℝ E :=
    { inner := M
      conj_inner_symm := fun x y => by simpa using hs y x
      re_inner_nonneg := hn
      add_left := ha
      smul_left := fun x y r => by simpa using hc x y r
      definite := hd }
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := E)
  let := InnerProductSpace.ofCore c.toCore
  let f := stdOrthonormalBasis ℝ E
  exact ⟨f, orthonormal_iff_ite.mp f.orthonormal⟩

/-- At the left endpoint the initial position determines the path.
Thus the integrated mass is strictly positive on all nonzero data. -/
lemma mass_pos (hb : 0 < b) (hu : Continuous u) (h : u 0 ≠ 0) :
    0 < massPair b u u := by
  apply intervalIntegral.integral_pos hb (hu.inner hu).continuousOn
  · intro t _
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · exact ⟨0, ⟨le_rfl, hb.le⟩, by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr h) _⟩

theorem modes_at (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (e : Phase.Evolves L b X Y) (z : ℝ) :
    ∃ u : Fin (Module.finrank ℝ (Initial (Y z b))) → ℝ → Euc m,
      (∀ i, Mode b L z (u i)) ∧
      ∀ i j, massPair b (u i) (u j) = if i = j then 1 else 0 := by
  let E := Initial (Y z b)
  let f (x : E) := path hb Y z x.val
  let M (x y : E) := massPair b (f x) (f y)
  have hf (x : E) : Continuous (f x) := (path_spec hb e z x.val).1.continuous
  have hx (x : E) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) b) : f x t = act x.val (X z t) :=
    ((path_spec hb e z x.val).2 t (by rwa [uIcc_of_le hb.le] at ht)).1
  have hi (x y : E) : IntervalIntegrable (fun t => ⟪f x t, f y t⟫) volume 0 b :=
    ((hf x).inner (hf y)).intervalIntegrable _ _
  have ha (x y w : E) : M (x+y) w = M x w + M y w := by
    unfold M massPair
    rw [← intervalIntegral.integral_add (hi x w) (hi y w)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hx _ t ht, hx x t ht, hx y t ht]
    simp [WithLp.toLp_add, inner_add_left]
  have hc (x y : E) (r : ℝ) : M (r • x) y = r * M x y := by
    unfold M massPair
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hx _ t ht, hx x t ht]
    simp [WithLp.toLp_smul, real_inner_smul_left]
  have hn (x : E) : 0 ≤ M x x :=
    intervalIntegral.integral_nonneg hb.le fun t _ => by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
  have hd (x : E) (h : M x x = 0) : x = 0 := by
    by_contra hne
    refine (mass_pos hb (hf x) ?_).ne' h
    rw [hx x 0 (by simp [hb.le]), (e z).1, act_apply]
    simp [Matrix.toEuclideanLin]
    exact hne
  obtain ⟨g, hg⟩ := choose_basis M (fun _ _ => mass_comm _ _ _) ha hc hn hd
  exact ⟨fun i => f (g i), fun i => path_mode hb hL e z (g i), hg⟩

section Sums
variable {ι : Type} {f : ι → ℝ → Euc m} {μ : ι → ℝ}

lemma smooth_sum (hf : ∀ i, ContDiff ℝ 1 (f i)) (s : Finset ι) (a : ι → ℝ) :
    ContDiff ℝ 1 (∑ i ∈ s, a i • f i) := by
  rw [show (∑ i ∈ s, a i • f i) = (fun t => ∑ i ∈ s, a i • f i t) by
    funext t; simp only [Finset.sum_apply, Pi.smul_apply]]
  exact ContDiff.sum fun i _ => (hf i).const_smul (a i)

lemma pair_sum (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hv : ContDiff ℝ 1 v) (hf : ∀ i, ContDiff ℝ 1 (f i)) (s : Finset ι) (a : ι → ℝ) :
    pair b L (∑ i ∈ s, a i • f i) v = ∑ i ∈ s, a i * pair b L (f i) v := by
  have hi (i) (_ : i ∈ s) := (density_int hb hL (hf i) hv).const_mul (a i)
  unfold pair
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hi]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd (i) (_ : i ∈ s) : DifferentiableAt ℝ (a i • f i) t :=
    ((hf i).differentiable one_ne_zero t).const_smul _
  simp only [density, deriv_sum hd, deriv_const_smul_field, Finset.sum_apply, Pi.smul_apply,
    map_sum, map_smul, sum_inner, real_inner_smul_left, mul_sub, Finset.sum_sub_distrib]

lemma mass_sum (b : ℝ) (hv : ContDiff ℝ 1 v)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (s : Finset ι) (a : ι → ℝ) :
    massPair b v (∑ i ∈ s, a i • f i) = ∑ i ∈ s, a i * massPair b v (f i) := by
  have hi (i) (_ : i ∈ s) := ((hv.continuous.inner (𝕜 := ℝ) (hf i).continuous).intervalIntegrable
    0 b (μ := volume)).const_mul (a i)
  unfold massPair
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hi]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right]

/-- The exact energy identity is valid before finiteness of the set of
all modes is known. Only the coefficient support must be finite. -/
theorem diagonal [DecidableEq ι] (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hf : ∀ i, Mode b L (μ i) (f i))
    (ho : ∀ i j, massPair b (f i) (f j) = if i = j then 1 else 0)
    (s : Finset ι) (a : ι → ℝ) :
    freeForm b L (∑ i ∈ s, a i • f i) = ∑ i ∈ s, μ i * a i ^ 2 := by
  have hc := fun i => (hf i).smooth
  have hu := smooth_sum hc s a
  rw [freeForm_eq, pair_sum hb hL hu hc]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hf i).weak _ hu, mass_sum b (hc i) hc, Finset.sum_eq_single_of_mem i hi]
  · rw [ho, ite_eq_left rfl]
    ring
  · intro j _ hne
    rw [ho, ite_eq_right (Ne.symm hne), mul_zero]

end Sums

section Sampling

/-- One-dimensional energy estimate. Integrating the square of
`(y - x) * ‖u'‖ - ‖u y - u x‖` avoids any appeal to a Sobolev embedding. -/
theorem increment {x y : ℝ} (hxy : x ≤ y) (hu : ContDiff ℝ 1 u) :
    ‖u y - u x‖ ^ 2 ≤ (y - x) * ∫ t in x..y, ‖deriv u t‖ ^ 2 := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  let d := y - x
  let D := ‖u y - u x‖
  have hd : 0 < d := sub_pos.mpr h
  have hD : 0 ≤ D := norm_nonneg _
  have hc := (contDiff_one_iff_deriv.mp hu).2
  have hi := hc.intervalIntegrable x y (μ := volume)
  have hl := hi.norm.const_mul (2 * d * D)
  have hr := ((hc.norm.pow 2).intervalIntegrable x y (μ := volume)).const_mul (d^2)
  have hconst : IntervalIntegrable (fun _ => D^2) volume x y := intervalIntegrable_const
  have hq := intervalIntegral.integral_mono_on h.le hl (hr.add hconst)
    (fun t _ => show 2 * d * D * ‖deriv u t‖ ≤ d^2 * ‖deriv u t‖^2 + D^2 by
      nlinarith only [sq_nonneg (d * ‖deriv u t‖ - D)])
  rw [intervalIntegral.integral_add hr hconst, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hq
  have ht : D ≤ ∫ t in x..y, ‖deriv u t‖ := by
    have hh := intervalIntegral.norm_integral_le_integral_norm (f := deriv u) (μ := volume) h.le
    rwa [intervalIntegral.integral_deriv_eq_sub (fun t _ =>
      hu.differentiable one_ne_zero t) hi] at hh
  have hm := (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * d * D by positivity)).trans hq
  change 2 * d * D * D ≤ d ^ 2 * (∫ t in x..y, ‖deriv u t‖ ^ 2) + d * D ^ 2 at hm
  change D ^ 2 ≤ d * _
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hm]

lemma increment_global (hu : ContDiff ℝ 1 u) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) b) (hy : y ∈ Icc (0 : ℝ) b) :
    ‖u y - u x‖ ^ 2 ≤ dist y x * ∫ t in (0 : ℝ)..b, ‖deriv u t‖ ^ 2 := by
  have aux (r s : ℝ) (hr : r ∈ Icc (0 : ℝ) b) (hs : s ∈ Icc (0 : ℝ) b)
      (hrs : r ≤ s) :
      ‖u s - u r‖ ^ 2 ≤ dist s r * ∫ t in (0 : ℝ)..b, ‖deriv u t‖ ^ 2 := by
    have hi := ((contDiff_one_iff_deriv.mp hu).2.norm.pow 2).intervalIntegrable
      0 b (μ := volume)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs)]
    exact (increment hrs hu).trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval hr.1 hrs hs.2
        (ae_of_all _ fun _ => sq_nonneg _) hi) (sub_nonneg.mpr hrs))
  rcases le_total x y with h | h
  · exact aux x y hx hy h
  · rw [norm_sub_rev, dist_comm]
    exact aux y x hy hx h

/-- The values at finitely many points detect every strictly negative
direction of the form. The size of the net depends only on the interval
and a uniform bound for the operator norm of the potential. -/
theorem sampling (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b)) :
    ∃ S : Set ℝ, S.Finite ∧
      ∀ u : ℝ → Euc m, ContDiff ℝ 1 u → (∀ t ∈ S, u t = 0) → 0 ≤ freeForm b L u := by
  have hc := op.continuous.comp_continuousOn hL
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max K 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := (b * C)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨S, hS, hf, hcover⟩ := (show IsCompact (Icc (0 : ℝ) b) from isCompact_Icc).finite_cover_balls hδ
  refine ⟨S, hf, fun u hu hz => ?_⟩
  let E := ∫ t in (0 : ℝ)..b, ‖deriv u t‖ ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hb.le fun _ _ => sq_nonneg _
  let V := fun t => ⟪op (L t) (u t), u t⟫
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : V t ≤ C * (δ * E) := by
    obtain ⟨s, hs, hd⟩ := Set.mem_iUnion₂.mp (hcover ht)
    have hsq := increment_global hu (hS hs) ht
    rw [hz s hs, sub_zero] at hsq
    have hs' : ‖u t‖ ^ 2 ≤ δ * E :=
      hsq.trans (mul_le_mul_of_nonneg_right (Metric.mem_ball.mp hd).le hE)
    calc
      V t ≤ ‖op (L t) (u t)‖ * ‖u t‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ C * ‖u t‖ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (((op (L t)).le_opNorm (u t)).trans
          (mul_le_mul_of_nonneg_right ((hK t ht).trans (le_max_left _ _)) (norm_nonneg _)))
          (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs' hC.le
  have hi : IntervalIntegrable V volume 0 b :=
    ((hc.clm_apply hu.continuous.continuousOn).inner
      hu.continuous.continuousOn).intervalIntegrable_of_Icc hb.le
  have he : IntervalIntegrable (fun t => ‖deriv u t‖ ^ 2) volume 0 b :=
    ((contDiff_one_iff_deriv.mp hu).2.norm.pow 2).intervalIntegrable _ _
  simp only [freeForm, potential_eq]
  change 0 ≤ ∫ t in (0 : ℝ)..b, ‖deriv u t‖ ^ 2 - V t
  rw [intervalIntegral.integral_sub he hi, sub_nonneg]
  refine (intervalIntegral.integral_mono_on hb.le hi
    (intervalIntegrable_const (c := C * (δ * E))) hV).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change b * (C * ((b * C)⁻¹ * E)) = E
  rw [← mul_assoc, mul_inv_cancel_left₀ (by positivity : b * C ≠ 0)]

end Sampling

/-- Linear independence of the samples forces finiteness even when the
index type is initially arbitrary. -/
theorem modes_finite {ι : Type} [DecidableEq ι] {f : ι → ℝ → Euc m} {μ : ι → ℝ}
    (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b))
    (hμ : ∀ i, μ i < 0) (hf : ∀ i, Mode b L (μ i) (f i))
    (ho : ∀ i j, massPair b (f i) (f j) = if i = j then 1 else 0) :
    Finite ι := by
  obtain ⟨S, hS, hs⟩ := sampling hb hL
  let := hS.fintype
  let g : ι → S → Euc m := fun i t => f i t.val
  have hl : LinearIndependent ℝ g := by
    apply linearIndependent_iff'.mpr
    intro s a he i hi
    have hz (t : ℝ) (ht : t ∈ S) : (∑ j ∈ s, a j • f j) t = 0 := by
      have h := congrFun he ⟨t, ht⟩
      simpa only [g, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using h
    have hp := hs _ (smooth_sum (fun j => (hf j).smooth) s a) hz
    rw [diagonal hb hL hf ho] at hp
    by_contra hn
    have hn' : ∑ j ∈ s, μ j * a j ^ 2 < ∑ _j ∈ s, (0 : ℝ) := by
      exact Finset.sum_lt_sum
        (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hμ j).le (sq_nonneg _))
        ⟨i, hi, mul_neg_of_neg_of_pos (hμ i) (sq_pos_of_ne_zero hn)⟩
    rw [Finset.sum_const_zero] at hn'
    exact hn'.not_ge hp
  exact hl.finite

/-- The dependent sum automatically omits the zero-dimensional kernels. -/
abbrev Index (ν : ℝ → ℕ) := Σ z : {z : ℝ // z < 0}, Fin (ν z.val)

theorem count {ν : ℝ → ℕ} {n : ℕ} (e : Index ν ≃ Fin n) {z : ℝ} (hz : z < 0) :
    ν z = (Finset.univ.filter fun j => (e.symm j).1.val = z).card := by
  calc
    ν z = (Finset.univ : Finset (Fin (ν z))).card := by simp
    _ = _ := by
      refine Finset.card_bij (fun i _ => e ⟨⟨z, hz⟩, i⟩) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro i hi j hj he
        simpa using e.injective he
      · intro j hj
        have he := (Finset.mem_filter.mp hj).2
        generalize h : e.symm j = k at he
        obtain ⟨⟨w, hw⟩, i⟩ := k
        change w = z at he
        subst w
        exact ⟨i, Finset.mem_univ _, by rw [← h, e.apply_symm_apply]⟩

end Neumann

open Neumann in
/-- Every negative Neumann crossing is accounted for, including its full
multiplicity. The proof uses only the given fundamental solutions. -/
theorem neumannSpectrum_proof : NeumannSpectrum := by
  intro m R hR L b hb hL hs X Y e
  let ν := fun z => Module.finrank ℝ (Initial (Y z b))
  choose g hg go using modes_at hb hL e
  let μ : Index ν → ℝ := fun i => i.1.val
  let f : Index ν → ℝ → Euc m := fun i => g i.1.val i.2
  have hμ (i : Index ν) : μ i < 0 := i.1.property
  have hf (i : Index ν) : Mode b L (μ i) (f i) := hg i.1.val i.2
  have ho (i j : Index ν) : massPair b (f i) (f j) = if i = j then 1 else 0 := by
    obtain ⟨z, i⟩ := i
    obtain ⟨w, j⟩ := j
    by_cases h : z = w
    · subst w
      simpa [f] using go z.val i j
    · have hne : μ ⟨z, i⟩ ≠ μ ⟨w, j⟩ := fun he => h (Subtype.ext he)
      rw [ite_eq_right (show (⟨z, i⟩ : Index ν) ≠ ⟨w, j⟩ from
        fun he => h (congrArg Sigma.fst he))]
      exact (hf _).orthogonal hb hs (hf _) hne
  let := modes_finite hb hL hμ hf ho
  let := Fintype.ofFinite (Index ν)
  let E := Fintype.equivFin (Index ν)
  refine ⟨_, fun i => μ (E.symm i), fun i => f (E.symm i),
    fun i => hμ _, fun i => (hf _).smooth, fun a => ?_, fun z hz => ?_⟩
  · apply diagonal hb hL (fun i => hf (E.symm i)) _ Finset.univ a
    intro i j
    simp [ho]
  · exact (nullity_eq hR _).trans (Neumann.count E hz)

/-- Lemma 8.2 now needs only the angular flow construction. -/
theorem Neumann.freeEnds_of_flow (flow : NeumannFlow) : FreeEnds :=
  freeEnds_proof flow neumannSpectrum_proof

end Drum
end
