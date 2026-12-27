-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Obstacle
public import Drum.Proofs.Layer

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {Y : Set (Euc d)} {a b p : ℝ}

/-!
The two Riesz layer identities used in Proposition A5.1.

The spectral inputs are the variational eigenvalue nonnegativity and
finite spectrum theorems already proved in Drum. The order-zero
identity is `layer_count`. For order one we prove the scalar integral
and then sum over the finite spectrum below the upper endpoint.
-/

/-- Pass from interval integrability to the half-open interval used
in the definition of `ObstacleLayers`. -/
private theorem oblIocOfInterval {f : ℝ → ℝ} (hb : 0 ≤ b)
    (h : IntervalIntegrable f volume 0 b) :
    IntegrableOn f (Ioc 0 b) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp h
  have hsub : Ioc (0 : ℝ) b ⊆ Icc 0 b := by
    intro x hx
    exact ⟨hx.1.le, hx.2⟩
  exact hi.mono_set hsub

/-- The weight is integrable even when its exponent is negative. -/
private theorem oblWeightIntegrable (hp : 0 < p) (hb : 0 ≤ b) :
    IntegrableOn (obstacleWeight p b) (Ioc 0 b) := by
  exact oblIocOfInterval hb (layer_int hp b)

/-- The elementary tail integral, by the substitution `t = b - x`.
The power integral used here is Mathlib's `integral_rpow`. -/
private theorem oblWeightTail (hp : 0 < p) (hab : a ≤ b) :
    (∫ x in Ioc a b, obstacleWeight p b x) = (b - a) ^ p := by
  rw [← intervalIntegral.integral_of_le hab]
  unfold obstacleWeight
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (p - 1)) b,
    sub_self, integral_rpow (Or.inl (by linarith : -1 < p - 1)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero,
    mul_div_cancel₀ _ hp.ne']

/-- The endpoint needs separate treatment when `p < 1`. -/
private theorem oblPowerStep {t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    t ^ (p - 1) * t = t ^ p := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    rw [mul_zero, Real.zero_rpow hp.ne']
  · simpa using (Real.rpow_add ht (p - 1) 1).symm

/-- On the active part of a single mode, write the linear factor
as `(b - a) - (b - x)`. This reduces its integral to two tails. -/
private theorem oblLinearIdentity (hp : 0 < p) {x : ℝ} (hx : x ≤ b) :
    (p + 1) * obstacleWeight p b x * (x - a) =
      (p + 1) * (b - a) * obstacleWeight p b x -
        p * obstacleWeight (p + 1) b x := by
  unfold obstacleWeight
  rw [show p + 1 - 1 = p by ring,
    ← oblPowerStep hp (sub_nonneg.mpr hx)]
  ring

/-- The normalized first moment on the active interval. -/
private theorem oblLinearTail (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioc a b,
      (p + 1) * (b - a) * obstacleWeight p b x -
        p * obstacleWeight (p + 1) b x) = (b - a) ^ (p + 1) := by
  have hp' : 0 < p + 1 := by positivity
  have hsub : Ioc a b ⊆ Ioc 0 b := Ioc_subset_Ioc ha le_rfl
  have hi : IntegrableOn (obstacleWeight p b) (Ioc a b) :=
    (oblWeightIntegrable hp (ha.trans hab)).mono_set hsub
  have hj : IntegrableOn (obstacleWeight (p + 1) b) (Ioc a b) :=
    (oblWeightIntegrable hp' (ha.trans hab)).mono_set hsub
  have hpow : (b - a) ^ p * (b - a) = (b - a) ^ (p + 1) := by
    simpa using oblPowerStep hp' (sub_nonneg.mpr hab)
  rw [integral_sub (hi.const_mul ((p + 1) * (b - a))) (hj.const_mul p),
    integral_const_mul, integral_const_mul,
    oblWeightTail hp hab, oblWeightTail hp' hab, ← hpow]
  ring

/-- A single eigenvalue contributes its positive part to the first
mean. Integrating this contribution raises its order from one to
`p + 1`, including the case of an eigenvalue exactly at `b`. -/
private theorem oblSingleMode (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn
      (fun x => (p + 1) * obstacleWeight p b x * max (x - a) 0)
      (Ioc 0 b) ∧
    (∫ x in Ioc 0 b, (p + 1) * obstacleWeight p b x * max (x - a) 0) =
      (max (b - a) 0) ^ (p + 1) := by
  have hp' : 0 < p + 1 := by positivity
  let g (x : ℝ) :=
    (p + 1) * (b - a) * obstacleWeight p b x -
      p * obstacleWeight (p + 1) b x
  have hi := oblWeightIntegrable hp (ha.trans hab)
  have hj := oblWeightIntegrable hp' (ha.trans hab)
  have hg : IntegrableOn g (Ioc 0 b) :=
    (hi.const_mul ((p + 1) * (b - a))).sub (hj.const_mul p)
  have he :
      (fun x => (p + 1) * obstacleWeight p b x * max (x - a) 0)
        =ᵐ[volume.restrict (Ioc 0 b)] (Ioi a).indicator g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases hax : a < x
    · simp only [Set.indicator, Set.mem_Ioi, if_pos hax,
        max_eq_left (sub_nonneg.mpr hax.le)]
      exact oblLinearIdentity hp hx.2
    · have hxa : x ≤ a := le_of_not_gt hax
      simp only [Set.indicator, Set.mem_Ioi, if_neg hax,
        max_eq_right (sub_nonpos.mpr hxa), mul_zero]
  constructor
  · have hind : Integrable ((Ioi a).indicator g)
        (volume.restrict (Ioc 0 b)) :=
      hg.indicator measurableSet_Ioi
    exact hind.congr he.symm
  · have hcut : Ioc 0 b ∩ Ioi a = Ioc a b := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨ha.trans_lt h.1, h.2⟩, h.1⟩⟩
    rw [integral_congr_ae he, setIntegral_indicator measurableSet_Ioi,
      hcut, max_eq_left (sub_nonneg.mpr hab)]
    exact oblLinearTail hp ha hab

/-- The same finite set of indices suffices at every energy `x ≤ b`.
The omitted terms vanish because the order is strictly positive. -/
private theorem oblFiniteRiesz (hne : Y ≠ ∅) (I : Finset ℕ)
    (hI : ∀ j : ℕ, j ∈ I ↔ dirichletEig0 Y j ≤ b)
    {q x : ℝ} (hq : 0 < q) (hx : x ≤ b) :
    riesz Y q x =
      ∑ j ∈ I, (max (x - dirichletEig0 Y j) 0) ^ q := by
  rw [riesz, if_neg hq.ne', rieszMean, if_neg hne]
  refine tsum_eq_sum (s := I) ?_
  intro j hj
  have hgt : b < dirichletEig0 Y j :=
    lt_of_not_ge fun h => hj ((hI j).mpr h)
  have hle : x ≤ dirichletEig0 Y j := hx.trans hgt.le
  rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow hq.ne']

/-- Sum the scalar identity with multiplicity. Finiteness allows the
integral and the spectral sum to be interchanged directly. -/
private theorem oblFirstMean (hne : Y ≠ ∅) (I : Finset ℕ)
    (hI : ∀ j : ℕ, j ∈ I ↔ dirichletEig0 Y j ≤ b)
    (hp : 0 < p) :
    IntegrableOn
      (fun x => (p + 1) * obstacleWeight p b x * riesz Y 1 x)
      (Ioc 0 b) ∧
    (∫ x in Ioc 0 b, (p + 1) * obstacleWeight p b x * riesz Y 1 x) =
      riesz Y (p + 1) b := by
  let f (j : ℕ) (x : ℝ) :=
    (p + 1) * obstacleWeight p b x * max (x - dirichletEig0 Y j) 0
  have hm (j : ℕ) (hj : j ∈ I) :
      IntegrableOn (f j) (Ioc 0 b) ∧
      (∫ x in Ioc 0 b, f j x) =
        (max (b - dirichletEig0 Y j) 0) ^ (p + 1) :=
    oblSingleMode hp (dirichletEig0_nonneg Y j) ((hI j).mp hj)
  have hi (j : ℕ) (hj : j ∈ I) :
      Integrable (f j) (volume.restrict (Ioc 0 b)) :=
    (hm j hj).1
  have he :
      (fun x => (p + 1) * obstacleWeight p b x * riesz Y 1 x)
        =ᵐ[volume.restrict (Ioc 0 b)]
          fun x => ∑ j ∈ I, f j x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (p + 1) * obstacleWeight p b x * riesz Y 1 x =
      ∑ j ∈ I, f j x
    rw [oblFiniteRiesz hne I hI zero_lt_one hx.2, Finset.mul_sum]
    simp only [f, Real.rpow_one]
  refine ⟨(integrable_finsetSum I hi).congr he.symm, ?_⟩
  have hp' : 0 < p + 1 := by positivity
  rw [integral_congr_ae he, integral_finsetSum I hi,
    oblFiniteRiesz hne I hI hp' le_rfl]
  exact Finset.sum_congr rfl fun j hj => (hm j hj).2

/-- The order-zero case is the closed counting function layer
identity proved in `Drum.Proofs.Layer`. -/
private theorem oblClosedCount (hd : 1 ≤ d) (hY : IsFiniteVolOpen Y)
    (hp : 0 < p) (hb : 0 < b) :
    IntegrableOn (fun x => obstacleWeight p b x * riesz Y 0 x)
      (Ioc 0 b) ∧
    (∫ x in Ioc 0 b, obstacleWeight p b x * riesz Y 0 x) =
      riesz Y p b := by
  obtain ⟨hi, he⟩ := layer_count hd hY hp hb
  rw [intervalIntegral.integral_of_le hb.le] at he
  simp only [riesz, if_pos rfl, if_neg hp.ne']
  exact ⟨oblIocOfInterval hb.le hi, he⟩

/-- The empty domain has zero sums at every order by definition. -/
private theorem oblEmptyDomain (d : ℕ) :
    ObstacleLayers (riesz (∅ : Set (Euc d))) := by
  have hz (q x : ℝ) : riesz (∅ : Set (Euc d)) q x = 0 := by
    simp [riesz, dirichletCount, rieszMean]
  intro r p b _ _ _
  simp only [hz, mul_zero]
  constructor
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · simp

/-- The two layer identities required by the obstacle comparison.
All spectral and integration inputs are proved in the imported files. -/
theorem obstacleLayers_proof :
    ∀ d : ℕ, 2 ≤ d → ∀ Y : Set (Euc d), IsOpen Y →
      volume Y < ⊤ → ObstacleLayers (riesz Y) := by
  intro d hd Y hY hfin
  rcases Y.eq_empty_or_nonempty with he | hne
  · subst Y
    exact oblEmptyDomain d
  have hd1 : 1 ≤ d := by omega
  have hvol : IsFiniteVolOpen Y :=
    ⟨hY, hY.measure_pos volume hne, hfin⟩
  intro r p b hr hp hb
  rcases hr with rfl | rfl
  · simpa only [zero_mul, zero_add, one_mul, add_zero] using
      oblClosedCount hd1 hvol hp hb
  · let I := (finite_spectrum hd1 hvol b).toFinset
    have hI : ∀ j : ℕ, j ∈ I ↔ dirichletEig0 Y j ≤ b := by
      intro j
      simp only [I, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have hne' : Y ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hne
    simpa only [one_mul] using oblFirstMean hne' I hI hp

end Drum
end
