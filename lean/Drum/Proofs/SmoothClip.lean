-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib
public import Drum.Defs.Trial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false

/-!
Smooth clipping for the reverse heat comparison in Section 3.

We regularize the absolute value by R ε t = √(t² + ε). The difference
of two translates, divided by two, is a smooth odd contraction. Its
limit is the signed clipping function, whose square gives the clipped
mass in Trial.ClipApproximation.

The scalar estimates, support inclusion and energy contraction are
proved below. We use the previously proved energy_mul for the initial
rescaling and Mathlib's dominated convergence theorem for the mass.
No additional analytical hypotheses are required.
-/

private def clip37Radius (ε t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + ε)

private def clip37Profile (ε t : ℝ) : ℝ :=
  (clip37Radius ε (t + 1) - clip37Radius ε (t - 1)) / 2

private def clip37Slope (ε t : ℝ) : ℝ :=
  ((t + 1) / clip37Radius ε (t + 1) -
    (t - 1) / clip37Radius ε (t - 1)) / 2

private def clip37Eps (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private lemma clip37Eps_pos (n : ℕ) : 0 < clip37Eps n := by
  unfold clip37Eps
  positivity

private lemma clip37Eps_tendsto :
    Tendsto clip37Eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {ε : ℝ}

private lemma clip37Radius_pos (hε : 0 < ε) (t : ℝ) :
    0 < clip37Radius ε t := by
  unfold clip37Radius
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) hε)

private lemma clip37Radius_sq (hε : 0 < ε) (t : ℝ) :
    clip37Radius ε t ^ 2 = t ^ 2 + ε := by
  unfold clip37Radius
  exact Real.sq_sqrt (add_nonneg (sq_nonneg t) hε.le)

private lemma clip37Radius_ge (hε : 0 < ε) (t : ℝ) :
    |t| ≤ clip37Radius ε t := by
  calc
    |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    _ ≤ Real.sqrt (t ^ 2 + ε) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
    _ = clip37Radius ε t := rfl

private lemma clip37Radius_smooth (hε : 0 < ε) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (clip37Radius ε) := by
  have hp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ 2 + ε) := by
    simp only [sq]
    exact (contDiff_id.mul contDiff_id).add contDiff_const
  apply contDiffOn_univ.mp
  unfold clip37Radius
  simp_rw [Real.sqrt_eq_rpow]
  refine hp.contDiffOn.rpow_const_of_ne ?_
  intro t _
  exact (add_pos_of_nonneg_of_pos (sq_nonneg t) hε).ne'

/-- Differentiate the defining square identity. Positivity permits
division by the regularized radius everywhere. -/
private lemma clip37Radius_deriv (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (clip37Radius ε) (t / clip37Radius ε t) t := by
  have hd := ((clip37Radius_smooth hε).differentiable (by simp) t).hasDerivAt
  have hprod := hd.mul hd
  change HasDerivAt
    (fun s => clip37Radius ε s * clip37Radius ε s) _ t at hprod
  have hfun : (fun s => clip37Radius ε s * clip37Radius ε s) =
      (fun s : ℝ => s * s + ε) := by
    funext s
    simpa only [sq] using clip37Radius_sq hε s
  rw [hfun] at hprod
  have hpoly := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).add_const ε
  have he := hprod.unique hpoly
  have hv : deriv (clip37Radius ε) t = t / clip37Radius ε t := by
    apply (eq_div_iff (clip37Radius_pos hε t).ne').mpr
    linarith only [he]
  rw [← hv]
  exact hd

/-- Rationalization gives the contraction estimate without any
differentiation or division at a zero of the input. -/
private lemma clip37Radius_lipschitz (hε : 0 < ε) (x y : ℝ) :
    |clip37Radius ε x - clip37Radius ε y| ≤ |x - y| := by
  have hp := add_pos (clip37Radius_pos hε x) (clip37Radius_pos hε y)
  have he : (clip37Radius ε x - clip37Radius ε y) *
      (clip37Radius ε x + clip37Radius ε y) = (x - y) * (x + y) := by
    calc
      _ = clip37Radius ε x ^ 2 - clip37Radius ε y ^ 2 := by ring
      _ = (x - y) * (x + y) := by
        rw [clip37Radius_sq hε, clip37Radius_sq hε]
        ring
  have hb : |x + y| ≤ clip37Radius ε x + clip37Radius ε y :=
    (abs_add_le x y).trans
      (add_le_add (clip37Radius_ge hε x) (clip37Radius_ge hε y))
  refine le_of_mul_le_mul_right ?_ hp
  calc
    _ = |(clip37Radius ε x - clip37Radius ε y) *
        (clip37Radius ε x + clip37Radius ε y)| := by
      rw [abs_mul, abs_of_pos hp]
    _ = |x - y| * |x + y| := by rw [he, abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private lemma clip37Profile_zero (ε : ℝ) :
    clip37Profile ε 0 = 0 := by
  norm_num [clip37Profile, clip37Radius]

private lemma clip37Profile_smooth (hε : 0 < ε) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (clip37Profile ε) := by
  have hr := clip37Radius_smooth hε
  have hp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t + 1) :=
    contDiff_id.add contDiff_const
  have hm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t - 1) :=
    contDiff_id.sub contDiff_const
  unfold clip37Profile
  simp only [div_eq_mul_inv]
  exact ((hr.comp hp).sub (hr.comp hm)).mul contDiff_const

/-- The two bounds follow by comparing the two shifted arguments,
and then reflecting the second argument using evenness of the radius. -/
private lemma clip37Profile_bound (hε : 0 < ε) (t : ℝ) :
    |clip37Profile ε t| ≤ min 1 |t| := by
  have hd : 0 < |(2 : ℝ)| := by norm_num
  rw [clip37Profile, abs_div]
  refine le_min ((div_le_iff₀ hd).mpr ?_) ((div_le_iff₀ hd).mpr ?_)
  · rw [one_mul]
    have h := clip37Radius_lipschitz hε (t + 1) (t - 1)
    rw [show t + 1 - (t - 1) = 2 by ring] at h
    exact h
  · have h := clip37Radius_lipschitz hε (t + 1) (-(t - 1))
    have he : clip37Radius ε (-(t - 1)) = clip37Radius ε (t - 1) := by
      unfold clip37Radius
      rw [show (-(t - 1)) ^ 2 = (t - 1) ^ 2 by ring]
    rw [he, show t + 1 - -(t - 1) = t * 2 by ring, abs_mul] at h
    exact h

private lemma clip37_sq_le_one {x : ℝ} (hx : |x| ≤ 1) :
    x ^ 2 ≤ 1 := by
  simpa only [sq_abs, one_pow] using
    pow_le_pow_left₀ (abs_nonneg x) hx 2

private lemma clip37Profile_sq_bound (hε : 0 < ε) (t : ℝ) :
    clip37Profile ε t ^ 2 ≤ min 1 (t ^ 2) := by
  have h := clip37Profile_bound hε t
  refine le_min (clip37_sq_le_one (h.trans (min_le_left _ _))) ?_
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (h.trans (min_le_right _ _)) 2

private lemma clip37Profile_deriv (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (clip37Profile ε) (clip37Slope ε t) t := by
  have hp : HasDerivAt (fun s : ℝ => clip37Radius ε (s + 1))
      ((t + 1) / clip37Radius ε (t + 1)) t := by
    simpa only [Function.comp_def, smul_eq_mul, mul_one, one_mul] using
      (clip37Radius_deriv hε (t + 1)).comp t ((hasDerivAt_id' t).add_const 1)
  have hm : HasDerivAt (fun s : ℝ => clip37Radius ε (s - 1))
      ((t - 1) / clip37Radius ε (t - 1)) t := by
    simpa only [Function.comp_def, smul_eq_mul, mul_one, one_mul] using
      (clip37Radius_deriv hε (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)
  exact (hp.sub hm).div_const 2

private lemma clip37Slope_bound (hε : 0 < ε) (t : ℝ) :
    |clip37Slope ε t| ≤ 1 := by
  have h (s : ℝ) : |s / clip37Radius ε s| ≤ 1 := by
    rw [abs_div, abs_of_pos (clip37Radius_pos hε s),
      div_le_iff₀ (clip37Radius_pos hε s), one_mul]
    exact clip37Radius_ge hε s
  obtain ⟨hp, hp'⟩ := abs_le.mp (h (t + 1))
  obtain ⟨hm, hm'⟩ := abs_le.mp (h (t - 1))
  unfold clip37Slope
  exact abs_le.mpr ⟨by linarith only [hp, hm'], by linarith only [hp', hm]⟩

private lemma clip37Sharp_sq (t : ℝ) :
    ((|t + 1| - |t - 1|) / 2) ^ 2 = min 1 (t ^ 2) := by
  rcases le_total t (-1) with hl | hl
  · have hs : 1 ≤ t ^ 2 := by
      nlinarith only [hl, sq_nonneg (t + 1)]
    rw [abs_of_nonpos (show t + 1 ≤ 0 by linarith),
      abs_of_nonpos (show t - 1 ≤ 0 by linarith), min_eq_left hs]
    ring
  rcases le_total t 1 with hu | hu
  · have hs : t ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ t + 1 by linarith)
        (sub_nonneg.mpr hu)]
    rw [abs_of_nonneg (show 0 ≤ t + 1 by linarith),
      abs_of_nonpos (sub_nonpos.mpr hu), min_eq_right hs]
    ring
  · have hs : 1 ≤ t ^ 2 := by
      nlinarith only [hu, sq_nonneg (t - 1)]
    rw [abs_of_nonneg (show 0 ≤ t + 1 by linarith),
      abs_of_nonneg (sub_nonneg.mpr hu), min_eq_left hs]
    ring

private lemma clip37Profile_sq_tendsto (t : ℝ) :
    Tendsto (fun n => clip37Profile (clip37Eps n) t ^ 2)
      atTop (𝓝 (min 1 (t ^ 2))) := by
  have hr (s : ℝ) :
      Tendsto (fun n => clip37Radius (clip37Eps n) s) atTop (𝓝 |s|) := by
    have h : Tendsto (fun n => s ^ 2 + clip37Eps n)
        atTop (𝓝 (s ^ 2 + 0)) :=
      tendsto_const_nhds.add clip37Eps_tendsto
    rw [add_zero] at h
    have h' : Tendsto (fun n => clip37Radius (clip37Eps n) s)
        atTop (𝓝 (Real.sqrt (s ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp h
    rwa [Real.sqrt_sq_eq_abs] at h'
  rw [← clip37Sharp_sq t]
  exact (((hr (t + 1)).sub (hr (t - 1))).div_const 2).pow 2

variable {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ}

/-- Vanishing at zero preserves both compact support and the
requirement that the closed support lie inside the domain. -/
private lemma clip37_test (hε : 0 < ε) (hu : u ∈ testFunctions U) :
    clip37Profile ε ∘ u ∈ testFunctions U := by
  have hs : tsupport (clip37Profile ε ∘ u) ⊆ tsupport u := by
    apply closure_mono
    intro x hx
    change clip37Profile ε (u x) ≠ 0 at hx
    change u x ≠ 0
    intro he
    exact hx (by rw [he, clip37Profile_zero])
  exact ⟨(clip37Profile_smooth hε).comp hu.1,
    hu.2.1.comp_left (g := clip37Profile ε) (clip37Profile_zero ε),
    hs.trans hu.2.2⟩

private lemma clip37_grad_integrable (hu : u ∈ testFunctions U) :
    Integrable (gradSq u) := by
  unfold gradSq
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (pd i u) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hu.1.continuous_fderiv (by simp))
  have hs : HasCompactSupport (pd i u) :=
    hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact (show Continuous (fun x => pd i u x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

private lemma clip37_pd (hε : 0 < ε) (hu : u ∈ testFunctions U)
    (i : Fin d) (x : Euc d) :
    pd i (clip37Profile ε ∘ u) x = pd i u x * clip37Slope ε (u x) := by
  have hi := (hu.1.differentiable (by simp) x).hasFDerivAt
  have ho := (clip37Profile_deriv hε (u x)).hasFDerivAt
  have h := (ho.comp x hi).fderiv
  simpa [pd, smul_eq_mul, mul_comm] using
    congrArg (fun L : Euc d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h

/-- The chain rule bounds each squared partial derivative separately. -/
private lemma clip37_energy_le (hε : 0 < ε) (hu : u ∈ testFunctions U) :
    energy (clip37Profile ε ∘ u) ≤ energy u := by
  have hw := clip37_test hε hu
  unfold energy
  refine integral_mono (clip37_grad_integrable hw)
    (clip37_grad_integrable hu) fun x => ?_
  unfold gradSq
  refine Finset.sum_le_sum fun i _ => ?_
  rw [clip37_pd hε hu i x, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (clip37_sq_le_one (clip37Slope_bound hε (u x)))

/-- The clipped square itself dominates every approximant. Compact
support makes this bound integrable on the whole Euclidean space. -/
private lemma clip37_mass_tendsto (hu : u ∈ testFunctions U) :
    Tendsto (fun n => mass (clip37Profile (clip37Eps n) ∘ u))
      atTop (𝓝 (∫ x in U, min 1 (u x ^ 2))) := by
  have hi : Integrable (fun x => min 1 (u x ^ 2)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.min (hu.1.continuous.pow 2)
    · exact hu.2.1.comp_left (g := fun t : ℝ => min 1 (t ^ 2)) (by simp)
  have he : (∫ x in U, min 1 (u x ^ 2)) = ∫ x, min 1 (u x ^ 2) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx0 : u x = 0 := by
      by_contra hn
      exact hx (hu.2.2 (subset_tsupport u (Function.mem_support.mpr hn)))
    simp [hx0]
  rw [he]
  change Tendsto (fun n => ∫ x, clip37Profile (clip37Eps n) (u x) ^ 2)
    atTop (𝓝 (∫ x, min 1 (u x ^ 2)))
  refine tendsto_integral_of_dominated_convergence
    (fun x => min 1 (u x ^ 2)) (fun n => ?_) hi (fun n => ?_) ?_
  · have hc := (clip37Profile_smooth (clip37Eps_pos n)).continuous.comp hu.1.continuous
    exact (hc.pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact clip37Profile_sq_bound (clip37Eps_pos n) (u x)
  · exact Eventually.of_forall fun x => clip37Profile_sq_tendsto (u x)

/-- Smooth approximants for the clipped Rayleigh trial of Section 3.
The rescaling contributes exactly the factor 1 + z to the energy.
The subsequent smooth clipping can only decrease that energy. -/
theorem clipApproximation_proof : Trial.ClipApproximation := by
  intro d U _hU v hv z hz
  let a := Real.sqrt (1 + z)
  let u : Euc d → ℝ := a • v
  have hu : u ∈ testFunctions U := (testFunctions U).smul_mem a hv
  have ha : a ^ 2 = 1 + z := Real.sq_sqrt (by positivity)
  have he : energy u = (1 + z) * energy v := by
    change energy (a • v) = _
    rw [energy_mul hv a, ha]
  refine ⟨fun n => clip37Profile (clip37Eps n) ∘ u, ?_, ?_⟩
  · intro n
    have hε := clip37Eps_pos n
    refine ⟨clip37_test hε hu, ?_, (clip37_energy_le hε hu).trans_eq he⟩
    intro x
    exact (clip37Profile_bound hε (u x)).trans (min_le_left _ _)
  · have hlim := clip37_mass_tendsto hu
    have hclip : (fun x => min 1 (u x ^ 2)) = fun x => clipSq z (v x) := by
      funext x
      change min 1 ((a * v x) ^ 2) = min 1 ((1 + z) * v x ^ 2)
      rw [mul_pow, ha]
    rw [hclip] at hlim
    exact hlim

end Drum
end
