-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Crossing
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Drum
open Classical Real

set_option autoImplicit false

variable {d m : ℕ} {U : Set (Euc d)}

private lemma lc8_test_trace (A O : Mat m) (hO : O.transpose * O = 1) :
    (∑ i, max (-(O.transpose * A * O) i i) 0) ≤ negativeTrace A := by
  unfold negativeTrace
  refine le_csSup ?_ ⟨O, hO, rfl⟩
  refine ⟨∑ _i : Fin m, ∑ j, ∑ k, |A k j|, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  refine Finset.sum_le_sum fun i _ => max_le ?_ (by positivity)
  have hc (k : Fin m) : |S k i| ≤ 1 := by
    have hx : ∑ j, S j i ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrArg (fun M : Mat m => M i i) hS
    have hy := (Finset.single_le_sum (f := fun j => S j i ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq hx
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hc j)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hc k))

def freeEndsCorrection (R : Mat m) (L : ℝ → Mat m) (t : ℝ) : Mat m :=
  R⁻¹ * (L t - (R * R) * (R * R)) * R⁻¹

/-- Negative modes in a finite interval with free ends. The nullity condition
relates the endpoint momentum of the fundamental solution to the Neumann
spectrum, with multiplicities. This is a separate spectral-theorem input. -/
def NeumannSpectrum : Prop :=
  ∀ {m : ℕ} (R : Mat m), R.PosDef → ∀ (L : ℝ → Mat m) (b : ℝ), 0 < b →
    ContinuousOn L (Icc 0 b) → (∀ t ∈ Icc 0 b, (L t).IsHermitian) →
    ∀ X Y, Phase.Evolves L b X Y →
    ∃ (n : ℕ) (μ : Fin n → ℝ) (u : Fin n → ℝ → Euc m),
      (∀ i, μ i < 0) ∧ (∀ i, ContDiff ℝ 1 (u i)) ∧
      (∀ a : Fin n → ℝ, freeForm b L (∑ i, a i • u i) = ∑ i, μ i * a i ^ 2) ∧
      ∀ z : ℝ, z < 0 → Phase.nullity R (Y z b) =
        (Finset.univ.filter fun j => μ j = z).card

/-- The analytic phase construction from Section 8. The hypotheses specify
the Neumann initial conditions and differential equation, the two wave
coordinates and the lift of their unitary determinant. The terminal
eigenangles start in the upper semicircle at a negative spectral parameter.
This input still includes the construction of the lift and its speed identity. -/
def NeumannFlow : Prop :=
  ∀ {m : ℕ} (R : Mat m), R.PosDef → ∀ (L : ℝ → Mat m) (b : ℝ), 0 < b →
    ContinuousOn L (Icc 0 b) → (∀ t ∈ Icc 0 b, (L t).IsHermitian) →
    IntervalIntegrable (phaseBound R L) volume 0 b ∧
    ∃ (X Y : ℝ → ℝ → Mat m) (W : ℝ → ℝ → Phase.CMat m)
        (a : ℝ) (θ : Fin m → ℝ → ℝ) (φ p : ℝ → ℝ),
      Phase.Evolves L b X Y ∧ a < 0 ∧
      (∀ z ∈ Icc a 0, ∀ t ∈ Icc 0 b, Phase.Cayley R (X z t) (Y z t) (W z t)) ∧
      (∀ i, ContinuousOn (θ i) (Icc a 0)) ∧ (∀ i, θ i a ∈ Ioo 0 π) ∧
      (∀ z ∈ Icc a 0, Phase.Terminal R (X z b) (Y z b) (W z b) (fun i => θ i z)) ∧
      φ 0 = (m : ℝ) * π / 2 ∧ φ b = (∑ i, θ i 0) / 2 ∧
      (∀ t ∈ Icc 0 b, Complex.exp ((2 * φ t : ℝ) * Complex.I) = (W 0 t).det) ∧
      IntervalIntegrable p volume 0 b ∧ ContinuousOn φ (Icc 0 b) ∧
      (∀ t ∈ Ioo 0 b, HasDerivAt φ (p t) t) ∧
      (∀ t ∈ Icc 0 b,
        ∃ O : Mat m, O.transpose * O = 1 ∧
          let Z := (Phase.liftMat O).conjTranspose * W 0 t * Phase.liftMat O
          (∀ i, ∑ j, ‖Z i j‖ ^ 2 = 1) ∧
          p t = Matrix.trace (R * R) +
            ∑ i, (1 - (Z i i).re) / 2 *
              (O.transpose * freeEndsCorrection R L t * O) i i)

/-- Lemma 8.2. Count the turns of continuous branches by the dimensions of
the negative Neumann eigenspaces. A branch reaching −1 exactly at zero
does not use up a negative eigenvalue. -/
theorem freeEnds_proof (flow : NeumannFlow) (spec : NeumannSpectrum) : FreeEnds := by
  intro m R hR L b hb hL hsym
  obtain ⟨hi, X, Y, W, a, θ, φ, p, hflow, ha, hcay, hc, hstart, htend, h0, hend', _, hp, hφ, hdφ, ht⟩ :=
    flow R hR L b hb hL hsym
  obtain ⟨n, μ, u, hμ, hu, hq, hmult⟩ := spec R hR L b hb hL hsym X Y hflow
  have hspeed : ∀ t ∈ Icc 0 b, phaseBound R L t ≤ p t := by
    intro t h
    obtain ⟨O, hO, hZ, he⟩ := ht t h
    let Z := (Phase.liftMat O).conjTranspose * W 0 t * Phase.liftMat O
    change ∀ i, ∑ j, ‖Z i j‖ ^ 2 = 1 at hZ
    let C := freeEndsCorrection R L t
    have hs : -(∑ i, (1 - (Z i i).re) / 2 * (O.transpose * C * O) i i) ≤
        negativeTrace C := by
      rw [← Finset.sum_neg_distrib]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (lc8_test_trace C O hO)
      have hnorm := (Finset.single_le_sum (f := fun j => ‖Z i j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (hZ i)
      have hr : |(Z i i).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (by nlinarith)
      obtain ⟨h₁, h₂⟩ := abs_le.mp hr
      generalize (O.transpose * C * O) i i = x
      rcases le_total 0 x with hx | hx
      · apply le_trans _ (le_max_right _ _)
        nlinarith
      · apply le_trans _ (le_max_left _ _)
        nlinarith
    change Matrix.trace (R * R) - negativeTrace C ≤ _
    rw [he]
    dsimp only [C] at *
    linarith
  have hend : φ b ≤ (m : ℝ) * π / 2 + π * n := by
    rw [hend']
    apply Phase.turn_bound ha θ hc (fun i => (hstart i).2) μ
    intro z hz
    have hz' : z ∈ Icc a 0 := ⟨hz.1, hz.2.le⟩
    exact (Phase.wall_multiplicity (hcay z hz' b ⟨hb.le, le_rfl⟩) (htend z hz')).trans_eq
      (hmult z hz.2)
  have hphase : (∫ t in (0 : ℝ)..b, phaseBound R L t) ≤ φ b - φ 0 := by
    refine (intervalIntegral.integral_mono_on hb.le hi hp hspeed).trans_eq ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hφ hdφ hp
  refine ⟨n, ⟨u, hu, ?_⟩, by linarith⟩
  intro a ha
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi'
  rw [hq]
  have hs := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun j => μ j * a j ^ 2) (g := fun _ => (0 : ℝ))
    (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hμ j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_neg_of_neg_of_pos (hμ i) (sq_pos_of_ne_zero hi')⟩
  simpa using hs

private lemma lc8_cancel (A D : Mat m)
    (hD : ∀ O : Mat m, O.transpose * O = 1 → ∀ i, 0 ≤ (O.transpose * D * O) i i) :
    negativeTrace (A - D) ≤ negativeTrace A + Matrix.trace D := by
  unfold negativeTrace
  refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨O, hO, rfl⟩
  have ht : Matrix.trace (O.transpose * D * O) = Matrix.trace D := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, mul_eq_one_comm.mp hO, one_mul]
  refine le_trans ?_ (add_le_add (lc8_test_trace A O hO) ht.le)
  simp only [Matrix.trace, Matrix.diag_apply, ← Finset.sum_add_distrib,
    mul_sub, sub_mul, Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ => max_le ?_ ?_
  · linarith [le_max_left (-(O.transpose * A * O) i i) (0 : ℝ)]
  · exact add_nonneg (le_max_right _ _) (hD O hO i)

/-- The scalar estimate reused with the averaged gradient in Corollary 8.3. -/
theorem strictCount_quadratic (X Y : ℝ) :
    (π / 2) ^ 2 * (X ^ 2 + 12 * Y ^ 2 + 3 * √3 * X * Y) ≤
      32 * (X ^ 2 + Y ^ 2) := by
  have h₃ : (√3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hq : X ^ 2 + 12 * Y ^ 2 + 3 * √3 * X * Y ≤
      51 / 4 * (X ^ 2 + Y ^ 2) := by
    nlinarith [sq_nonneg X, sq_nonneg (√3 * Y - 6 * X),
      congrArg (fun z : ℝ => z * Y ^ 2) h₃]
  have hp : (π / 2) ^ 2 * (51 / 4) ≤ 32 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d4]
  refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

def countBulk (v : Euc d → ℝ) (x : Euc d) : ℝ :=
  sin (π / 2 * v x) ^ 2 - (d : ℝ) * (π / 2) ^ 2 * gradSq v x

/-- The fourth root is the coefficient from the weighted Cauchy--Schwarz
and Gamma log-convexity estimates, before rounding up to 3/4. -/
def countVariationFactor (d : ℕ) : ℝ :=
  if d = 1 then 0 else √(√(π ^ 2 / 32)) * d / √((d : ℝ) - 1)

def countVariation (v : Euc d → ℝ) (x : Euc d) : ℝ :=
  countVariationFactor d * (2 * (π / 2) * |cos (π / 2 * v x)| * √(gradSq v x))

private lemma lc8_ratio (hd : 1 ≤ d) :
    2 * countVariationFactor d ≤ 3 * √3 * √(timeScale d 1 1) := by
  have hs := timeScale_pos hd (show (0 : ℝ) ≤ 1 by norm_num) zero_lt_one
  have hp : √(√(π ^ 2 / 32)) ≤ 3 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_d4]
  by_cases h : d = 1
  · rw [countVariationFactor, if_pos h, mul_zero]
    positivity
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have ht : 0 < (d : ℝ) - 1 := by linarith
  rw [countVariationFactor, if_neg h, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * (3 / 4 * (d : ℝ)) := by gcongr
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      simp only [mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le,
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      unfold timeScale
      nlinarith

private lemma lc8_point (hd : 1 ≤ d) (v : Euc d → ℝ) (x : Euc d) :
    1 - 32 * ((1 - v x) ^ 2 + timeScale d 1 1 * gradSq v x) ≤
      countBulk v x - countVariation v x := by
  let c := π / 2
  let s := timeScale d 1 1
  let X := |1 - v x|
  let G := √(gradSq v x)
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < s := timeScale_pos hd (by norm_num) zero_lt_one
  have hg : 0 ≤ gradSq v x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hX : 0 ≤ X := abs_nonneg _
  have hcos : |cos (c * v x)| ≤ c * X := by
    rw [← Real.sin_pi_div_two_sub]
    refine Real.abs_sin_le_abs.trans_eq ?_
    rw [show π / 2 - c * v x = c * (1 - v x) by unfold c; ring,
      abs_mul, abs_of_pos hc]
  have hw : 1 - sin (c * v x) ^ 2 ≤ c ^ 2 * X ^ 2 := by
    rw [← mul_pow]
    nlinarith [Real.sin_sq_add_cos_sq (c * v x), sq_abs (cos (c * v x)),
      pow_le_pow_left₀ (abs_nonneg _) hcos 2]
  have hY : (√s * G) ^ 2 = s * gradSq v x := by
    rw [mul_pow, Real.sq_sqrt hs.le, show G ^ 2 = gradSq v x from Real.sq_sqrt hg]
  have he : (d : ℝ) * c ^ 2 * gradSq v x ≤ c ^ 2 * (12 * (√s * G) ^ 2) := by
    rw [hY]
    have hd' : (d : ℝ) ≤ 12 * s := by unfold s timeScale; linarith
    nlinarith only [mul_le_mul_of_nonneg_right hd' (mul_nonneg (sq_nonneg c) hg)]
  have hv : countVariation v x ≤ c ^ 2 * (3 * √3 * X * (√s * G)) := by
    have hf : 0 ≤ countVariationFactor d := by
      unfold countVariationFactor
      split <;> positivity
    change countVariationFactor d * (2 * c * |cos (c * v x)| * G) ≤ _
    calc
      _ ≤ countVariationFactor d * (2 * c * (c * X) * G) := by gcongr
      _ = (2 * countVariationFactor d) * (c ^ 2 * X * G) := by ring
      _ ≤ (3 * √3 * √s) * (c ^ 2 * X * G) :=
        mul_le_mul_of_nonneg_right (lc8_ratio hd) (by positivity)
      _ = _ := by ring
  have hq := strictCount_quadratic X (√s * G)
  change 1 - 32 * ((1 - v x) ^ 2 + s * gradSq v x) ≤
    sin (c * v x) ^ 2 - (d : ℝ) * c ^ 2 * gradSq v x - countVariation v x
  rw [← hY, ← show X ^ 2 = (1 - v x) ^ 2 from sq_abs _]
  dsimp only [c] at hw he hv ⊢
  linarith only [hw, he, hv, hq]

/-- Finite transverse compression. The trial is the spatial sine cutoff
times the inverse Fourier isometry applied to the coefficient path. -/
structure CountSlice (d m : ℕ) where
  axis : Fin d
  a : ℝ
  b : ℝ
  R : Mat m
  T : ℝ → Mat m
  Q : ℝ → Mat m
  K : ℝ → Mat m
  E : ℝ → Mat m
  J : (ℝ → Euc m) →ₗ[ℝ] (Euc d → ℝ)

namespace CountSlice

variable (A : CountSlice d m)

def L (t : ℝ) : Mat m :=
  (A.R * A.R) * A.T t * (A.R * A.R) + (A.K t + A.E t) - A.Q t

def D (t : ℝ) : Mat m :=
  A.R * A.R - A.R * A.T t * A.R + A.R⁻¹ * A.Q t * A.R⁻¹

def H (t : ℝ) : Mat m := A.R⁻¹ * (A.K t + A.E t) * A.R⁻¹

def signal (t : ℝ) : ℝ :=
  Matrix.trace (A.R * A.T t * A.R) - Matrix.trace (A.R⁻¹ * A.Q t * A.R⁻¹)

def trial (v : Euc d → ℝ) : (ℝ → Euc m) →ₗ[ℝ] (Euc d → ℝ) where
  toFun u x := sin (π / 2 * v x) * A.J u x
  map_add' u w := by funext x; simp [mul_add]
  map_smul' r u := by funext x; simp [mul_left_comm]

def axialGap (p y z : ℝ) : ℝ := (sin p * y + cos p * z) ^ 2 - y ^ 2 - z ^ 2

/-- Our finite-dimensional operator inputs. The positivity field is the
diagonal test for R(I-T)R + R⁻¹QR⁻¹. The last field is the transverse
integration by parts identity with the nonpositive transverse cutoff
remainder discarded. It retains the entire axial derivative error. -/
structure Good (v : Euc d → ℝ) : Prop where
  hb : 0 < A.b
  hR : A.R.PosDef
  inv : A.R⁻¹ * A.R = 1
  cont : ContinuousOn A.L (Icc 0 A.b)
  symm : ∀ t ∈ Icc 0 A.b, (A.L t).IsHermitian
  pos : ∀ t ∈ Icc 0 A.b, ∀ O : Mat m, O.transpose * O = 1 →
    ∀ i, 0 ≤ (O.transpose * A.D t * O) i i
  ip : IntervalIntegrable (phaseBound A.R A.L) volume 0 A.b
  it : IntervalIntegrable A.signal volume 0 A.b
  ik : IntervalIntegrable (fun t => negativeTrace (A.H t)) volume 0 A.b
  smooth : ∀ u, ContDiff ℝ 1 u → ContDiff ℝ 1 (A.J u)
  ibp : ∀ u, ContDiff ℝ 1 u →
    energy (A.trial v u) - mass (A.trial v u) ≤ freeForm A.b A.L u +
      ∫ x in {x : Euc d | x A.axis ∈ Icc A.a (A.a + A.b)},
        axialGap (π / 2 * v x) (A.J (deriv u) x) (π / 2 * pd A.axis v x * A.J u x)

theorem phase_le {v : Euc d → ℝ} (h : A.Good v) (t : ℝ) (ht : t ∈ Icc 0 A.b) :
    A.signal t - negativeTrace (A.H t) ≤ phaseBound A.R A.L t := by
  let F := A.R * A.R
  have hl : A.R⁻¹ * F = A.R := by unfold F; rw [← mul_assoc, h.inv, one_mul]
  have hr : F * A.R⁻¹ = A.R := by
    unfold F
    rw [mul_assoc, mul_eq_one_comm.mp h.inv, mul_one]
  have h₁ : A.R⁻¹ * (F * A.T t * F) * A.R⁻¹ = A.R * A.T t * A.R := by
    rw [← mul_assoc A.R⁻¹ (F * A.T t) F, ← mul_assoc A.R⁻¹ F (A.T t), hl, mul_assoc _ F A.R⁻¹, hr]
  have h₂ : A.R⁻¹ * (F * F) * A.R⁻¹ = F := by
    rw [← mul_assoc, hl, mul_assoc, hr]
  have he : A.R⁻¹ * (A.L t - F * F) * A.R⁻¹ = A.H t - A.D t := by
    change A.R⁻¹ * (F * A.T t * F + (A.K t + A.E t) - A.Q t - F * F) * A.R⁻¹ = _
    rw [mul_sub, mul_sub, mul_add, sub_mul, sub_mul, add_mul, h₁, h₂]
    unfold H D
    dsimp only [F]
    abel
  have hc := lc8_cancel (A.H t) (A.D t) (h.pos t ht)
  have hd : Matrix.trace (A.D t) = Matrix.trace F - A.signal t := by
    simp only [D, signal, F, Matrix.trace_add, Matrix.trace_sub]
    ring
  rw [hd] at hc
  change _ ≤ Matrix.trace F - negativeTrace (A.R⁻¹ * (A.L t - F * F) * A.R⁻¹)
  rw [he]
  linarith

end CountSlice

/-- Fourier trial conditions. The two inequalities are simultaneous
finite-compression approximations to the Hilbert--Schmidt trace evaluation
and the four rank-one commutator estimate. The latter includes cyclicity,
the weighted integral estimate and Gamma log convexity. The parameter ε
absorbs both compression and frequency truncation errors. -/
def CountFourierInput : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ v ∈ testFunctions U, Integrable (gradSq v) ∧
      IntegrableOn (countBulk v) U ∧ IntegrableOn (countVariation v) U ∧
      ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (A : CountSlice d m), A.Good v ∧
        π * weylConst 0 d * (∫ x in U, countBulk v x) ≤
          (∫ t in (0 : ℝ)..A.b, A.signal t) + ε ∧
        (∫ t in (0 : ℝ)..A.b, negativeTrace (A.H t)) ≤
          π * weylConst 0 d * (∫ x in U, countVariation v x) + ε

/-- Standard form-core density and compactness of the coefficient sphere,
stated for the actual finite C¹ family. -/
def CountCoreDensity : Prop :=
  ∀ {d n : ℕ} {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ w : Fin n → Euc d → ℝ,
      (∀ i, ContDiff ℝ 1 (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ U) →
      (∀ a : Fin n → ℝ, a ≠ 0 → energy (∑ i, a i • w i) < mass (∑ i, a i • w i)) →
      ∃ (f : Fin n → Euc d → ℝ) (r : ℝ), (∀ i, f i ∈ testFunctions U) ∧ r < 1 ∧
        ∀ a : Fin n → ℝ, a ≠ 0 → energy (∑ i, a i • f i) < r * mass (∑ i, a i • f i)

private lemma lc8_ne (hU : IsFiniteVolOpen U) : U ≠ ∅ := by
  intro he
  simpa [he] using hU.2.1

private lemma lc8_minmax (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) {n : ℕ}
    (f : Fin n → Euc d → ℝ) (r : ℝ) (hf : ∀ i, f i ∈ testFunctions U)
    (hr : r < 1) (hq : ∀ a : Fin n → ℝ, a ≠ 0 →
      energy (∑ i, a i • f i) < r * mass (∑ i, a i • f i)) :
    n ≤ strictCount U 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ j =>
    have hlin : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      by_contra hi
      have H := hq a (fun e => hi (congrFun e i))
      rw [ha] at H
      simp [energy, gradSq, pd, mass] at H
    have he : dirichletEig0 U j ≤ r := by
      unfold dirichletEig0
      refine csInf_le ?_ ⟨Submodule.span ℝ (range f), ?_, ?_, ?_⟩
      · refine ⟨0, ?_⟩
        rintro q ⟨V, hV, hdim, hb⟩
        have hn : V ≠ ⊥ := by intro e; rw [e] at hdim; simp at hdim
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hw0
        have hs : HasCompactSupport (fun y => w y ^ 2) :=
          (hV hw).2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
        have hm : 0 < mass w :=
          (show Continuous (fun x => w x ^ 2) from (hV hw).1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
            hs (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
        exact le_of_not_gt fun hq' => (not_lt_of_ge (energy_nonneg w))
          ((hb w hw).trans_lt (mul_neg_of_neg_of_pos hq' hm))
      · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)
      · rw [finrank_span_eq_card hlin, Fintype.card_fin]
      · intro w hw
        obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
        by_cases ha : a = 0
        · simp [ha, energy, gradSq, pd, mass]
        · exact (hq a ha).le
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp
      (dirichletEig0_tendsto_atTop hd hU) 1).exists_forall_of_atTop
    have hfin : {i : ℕ | dirichletEig0 U i < 1}.Finite :=
      (Set.finite_lt_nat M).subset fun i hi =>
        lt_of_not_ge fun h => (not_lt_of_ge (hM i h)) hi
    have hsub : (Finset.range (j + 1) : Set ℕ) ⊆ {i | dirichletEig0 U i < 1} := by
      intro i hi
      exact (dirichletEig0_mono hd hU.1 (Set.nonempty_iff_ne_empty.mpr (lc8_ne hU))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_lt (he.trans_lt hr)
    rw [strictCount, if_neg (lc8_ne hU)]
    simpa using Set.ncard_le_ncard hsub hfin

lemma lc8_trial (core : CountCoreDensity) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (A : CountSlice d m)
    (hA : A.Good v) {n : ℕ} (hn : NegativeSpace A.b A.L n) :
    n ≤ strictCount U 1 := by
  obtain ⟨u, hu, hneg⟩ := hn
  have hw (i : Fin n) : ContDiff ℝ 1 (A.trial v (u i)) ∧
      HasCompactSupport (A.trial v (u i)) ∧ tsupport (A.trial v (u i)) ⊆ U := by
    have hs : tsupport (A.trial v (u i)) ⊆ tsupport v := by
      apply closure_mono
      intro x hx
      change sin (π / 2 * v x) * A.J (u i) x ≠ 0 at hx
      change v x ≠ 0
      intro he
      simp [he] at hx
    have hK : IsCompact (tsupport v) := hv.2.1
    refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
    have hv' : ContDiff ℝ 1 v := hv.1.of_le (by simp)
    exact ((contDiff_const.mul hv').sin).mul (hA.smooth _ (hu i))
  have hgap (p y z : ℝ) : CountSlice.axialGap p y z ≤ 0 := by
    have he : CountSlice.axialGap p y z = -(cos p * y - sin p * z) ^ 2 := by
      unfold CountSlice.axialGap
      linear_combination (y ^ 2 + z ^ 2) * Real.sin_sq_add_cos_sq p
    rw [he]
    exact neg_nonpos.mpr (sq_nonneg _)
  have htrial (a : Fin n → ℝ) (ha : a ≠ 0) :
      energy (∑ i, a i • A.trial v (u i)) < mass (∑ i, a i • A.trial v (u i)) := by
    have hs (s : Finset (Fin n)) : ContDiff ℝ 1 (∑ i ∈ s, a i • u i) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact contDiff_const
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (contDiff_const.smul (hu i)).add ih
    have ht := (hA.ibp _ (hs Finset.univ)).trans
      (add_le_of_nonpos_right (integral_nonpos fun _ => hgap _ _ _))
    simpa only [map_sum, map_smul] using sub_neg.mp (ht.trans_lt (hneg a ha))
  obtain ⟨f, r, hf, hr, hq⟩ := core hU (fun i => A.trial v (u i)) hw htrial
  exact lc8_minmax hd hU f r hf hr hq

private lemma lc8_unit (h : FreeEnds) (fourier : CountFourierInput)
    (core : CountCoreDensity) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    weylConst 0 d * vol U - strictCount U 1 ≤
      32 * weylConst 0 d * cost U (timeScale d 1 1) v := by
  obtain ⟨hg, hB, hV, approx⟩ := fourier hd hU v hv
  let s := timeScale d 1 1
  have hs : 0 < s := timeScale_pos hd (by norm_num) zero_lt_one
  have hc : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  have hv₁ : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have hv₂ : Integrable (fun x => v x ^ 2) :=
    (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
  have hi : IntegrableOn (fun x => (1 - v x) ^ 2) U := by
    simp_rw [sub_sq, one_pow, mul_one]
    exact (hc.sub (hv₁.integrableOn.const_mul _)).add hv₂.integrableOn
  have hi' : IntegrableOn (fun x => (1 - v x) ^ 2 + s * gradSq v x) U :=
    hi.add (hg.integrableOn.const_mul _)
  have hsp : vol U - 32 * cost U s v ≤
      (∫ x in U, countBulk v x) - ∫ x in U, countVariation v x := by
    calc
      _ ≤ ∫ x in U, 1 - 32 * ((1 - v x) ^ 2 + s * gradSq v x) := by
        rw [integral_sub hc (hi'.const_mul 32), integral_const_mul,
          integral_add hi (hg.integrableOn.const_mul s), integral_const_mul]
        have he : (∫ x in U, gradSq v x) ≤ energy v :=
          setIntegral_le_integral hg (Eventually.of_forall fun _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [show (∫ _ in U, (1 : ℝ)) = vol U by simp [vol, Measure.real]]
        unfold cost
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hs.le)) (by norm_num)) _
      _ ≤ ∫ x in U, countBulk v x - countVariation v x :=
        by
          refine integral_mono ?_ ?_ (fun x => lc8_point hd v x)
          · exact hc.sub (hi'.const_mul 32)
          · exact hB.sub hV
      _ = _ := integral_sub hB hV
  by_contra! hfail
  let ε := π * (weylConst 0 d * vol U - strictCount U 1 -
    32 * weylConst 0 d * cost U s v) / 3
  have hε : 0 < ε := div_pos (mul_pos Real.pi_pos (sub_pos.mpr hfail)) (by norm_num)
  obtain ⟨m, A, hA, hT, hK⟩ := approx ε hε
  obtain ⟨n, hn, hp⟩ := h A.R hA.hR A.L A.b hA.hb hA.cont hA.symm
  have hn' : (n : ℝ) ≤ strictCount U 1 := by
    exact_mod_cast lc8_trial core hd hU hv A hA hn
  have hall : (∫ t in (0 : ℝ)..A.b, A.signal t) -
      (∫ t in (0 : ℝ)..A.b, negativeTrace (A.H t)) ≤ π * strictCount U 1 := by
    rw [← intervalIntegral.integral_sub hA.it hA.ik]
    exact (intervalIntegral.integral_mono_on hA.hb.le (hA.it.sub hA.ik) hA.ip
      (A.phase_le hA)).trans (hp.trans (mul_le_mul_of_nonneg_left hn' Real.pi_pos.le))
  have hscaled := mul_le_mul_of_nonneg_left hsp
    (mul_pos Real.pi_pos (weylConst_pos (by norm_num : (0 : ℝ) ≤ 0) d)).le
  dsimp only [ε] at hε hT hK
  linarith only [hε, hT, hK, hall, hscaled]

/-- Exact transport of the smooth-core cost under positive dilation. -/
theorem strictCount_cost_dilate {k : ℝ} (hk : 0 < k) (hU : IsFiniteVolOpen U)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    IsFiniteVolOpen (dilateSet k U) ∧
    strictCount (dilateSet k U) 1 = strictCount U (k ^ 2) ∧
    ∃ w ∈ testFunctions (dilateSet k U),
      cost (dilateSet k U) (timeScale d 1 1) w = k ^ d * cost U (timeScale d 1 k) v := by
  let g := fun x : Euc d => k⁻¹ • x
  let V := dilateSet k U
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) g := (contDiff_const (c := k⁻¹)).smul contDiff_id
  have hvol : 0 < vol V := by
    unfold V
    rw [vol_dilateSet hk]
    exact mul_pos (pow_pos hk d) hU.vol_pos
  have hV : IsFiniteVolOpen V := by
    refine ⟨hU.1.preimage hg.continuous, pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
    · intro he
      simp [vol, he] at hvol
    · intro he
      simp [vol, he] at hvol
  refine ⟨hV, ?_, v ∘ g, ?_, ?_⟩
  · unfold strictCount
    rw [if_neg (lc8_ne hV), if_neg (lc8_ne hU)]
    congr 1
    ext j
    simp only [Set.mem_setOf_eq, dirichletEig0_dilateSet hk, zpow_neg, zpow_two, ← sq,
      inv_mul_lt_iff₀ (sq_pos_of_pos hk), one_mul, mul_one]
  · let e : Euc d ≃ₜ Euc d :=
      { toFun := g, invFun := fun x => k • x
        left_inv := fun x => smul_inv_smul₀ hk.ne' x
        right_inv := fun x => inv_smul_smul₀ hk.ne' x
        continuous_toFun := hg.continuous
        continuous_invFun := by fun_prop }
    exact ⟨hv.1.comp hg, hv.2.1.comp_homeomorph e, fun x hx =>
      hv.2.2 (tsupport_comp_subset_preimage v hg.continuous hx)⟩
  · have hdil (f : Euc d → ℝ) : (∫ x, f (g x)) = k ^ d * ∫ x, f x := by
      have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d)) f hk.le
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
      exact h
    have hi := hdil (U.indicator (fun x => (1 - v x) ^ 2))
    have hind : (fun x => U.indicator (fun y => (1 - v y) ^ 2) (g x)) =
        V.indicator (fun x => (1 - (v ∘ g) x) ^ 2) := by
      funext x
      simp [Set.indicator, V, dilateSet, g]
    rw [hind, integral_indicator hV.1.measurableSet, integral_indicator hU.1.measurableSet] at hi
    have hgrad (x : Euc d) : gradSq (v ∘ g) x = k⁻¹ ^ 2 * gradSq v (g x) := by
      unfold gradSq pd
      rw [Finset.mul_sum]
      have hfd : fderiv ℝ (fun y => v (k⁻¹ • y)) x = k⁻¹ • fderiv ℝ v (k⁻¹ • x) :=
        fderiv_comp_smul k⁻¹
      refine Finset.sum_congr rfl fun i _ => ?_
      change (fderiv ℝ (fun y => v (k⁻¹ • y)) x (EuclideanSpace.single i 1)) ^ 2 = _
      rw [hfd]
      change (k⁻¹ * fderiv ℝ v (g x) (EuclideanSpace.single i 1)) ^ 2 = _
      rw [mul_pow]
    have he : energy (v ∘ g) = k⁻¹ ^ 2 * (k ^ d * energy v) := by
      unfold energy
      simp_rw [hgrad]
      rw [integral_const_mul, hdil]
    change cost V _ _ = _
    unfold cost
    rw [hi, he]
    unfold timeScale
    field_simp <;> ring

/-- Theorem 8.1. The two additional inputs are the Fourier compression
estimates and ordinary smooth form-core approximation. -/
theorem strictCountBound_proof (h : FreeEnds) (fourier : CountFourierInput)
    (core : CountCoreDensity) : StrictCountBound := by
  intro d hd U hU k hk
  have hp : 0 < 32 * weylConst 0 d * k ^ d :=
    mul_pos (mul_pos (by norm_num) (weylConst_pos (by norm_num) d)) (pow_pos hk d)
  rw [← div_le_iff₀' hp]
  refine le_loss fun v hv => (div_le_iff₀' hp).mpr ?_
  obtain ⟨hV, hn, w, hw, hc⟩ := strictCount_cost_dilate hk hU hv
  have hu := lc8_unit h fourier core hd hV hw
  rw [vol_dilateSet hk, hn, hc] at hu
  linarith

end Drum
end
