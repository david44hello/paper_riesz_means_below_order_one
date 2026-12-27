-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Links
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier
open Real

/-- Diagonal heat bound in free space. -/
def peak (d : ℕ) (t : ℝ) : ℝ := (4 * π * t) ^ (-((d:ℝ)/2))

def truncation (d : ℕ) (L t : ℝ) :=
  ((d:ℝ)/(π*L^2)) ^ ((d:ℝ)/2) * exp (-(L^2)/(8*t))

def lower (d : ℕ) (δ t L : ℝ) :=
  peak d t * (1 - exp (-(δ^2)/t)) - truncation d L t

theorem halfTime (d : ℕ) {t : ℝ} (ht : 0 < t) :
    peak d (t/2) = peak d t * 2 ^ ((d:ℝ)/2) := by
  unfold peak
  rw [← mul_div_assoc, Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul]

theorem reflection_lower {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) :
    δ^2 / (1+δ^2) ≤ t * (1 - exp (-(δ^2)/t)) := by
  have ht0 : 0 < t := by linarith
  rw [neg_div, Real.exp_neg]
  have he : (1 + δ^2/t) ≤ exp (δ^2/t) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hh := one_div_le_one_div_of_le (by positivity) he
  rw [one_div, one_div] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) ht0.le)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ δ^4 by positivity)]

theorem chooseTime (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧
      4 * (exp (-t/8) * peak d (t/2)) ≤ peak d t * (1 - exp (-(δ^2)/t)) := by
  let B := (2:ℝ) ^ ((d:ℝ)/2)
  have hlim : Tendsto (fun t : ℝ => 4 * B * (t * exp (-t/8))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/8) (by norm_num)).const_mul (4*B)
    simp only [Real.rpow_one, mul_zero] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    rw [show -(1/8:ℝ)*x = -x / 8 by ring]
  have hc : 0 < δ ^ 2 / (1+δ^2) := by positivity
  obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hc))).exists
  have ht' : 0 < t := by linarith
  refine ⟨t, ht', ?_⟩
  rw [halfTime d ht']
  have hbound : 4 * B * exp (-t/8) ≤ 1 - exp (-(δ^2)/t) := by
    apply le_of_mul_le_mul_left _ ht'
    rw [show t * (4 * B * exp (-t/8)) = 4 * B * (t * exp (-t/8)) by ring]
    exact le_trans he.le (reflection_lower hδ ht)
  have hp : 0 ≤ peak d t := by unfold peak; positivity
  unfold B at hbound
  linarith only [mul_le_mul_of_nonneg_left hbound hp]

theorem truncation_limit {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L => truncation d L t) atTop (𝓝 0) := by
  have hd' : 0 < (d:ℝ)/2 := by exact div_pos (Nat.cast_pos.mpr hd) (by norm_num)
  have hq : Tendsto (fun L : ℝ => (d:ℝ)/(π*L^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop Real.pi_pos)
  have hr := hq.rpow_const (Or.inr hd'.le)
  rw [Real.zero_rpow hd'.ne'] at hr
  refine squeeze_zero' ?_ ?_ hr
  · filter_upwards with L
    unfold truncation
    positivity
  · filter_upwards with L
    unfold truncation
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))

/-- Time and radius are fixed before choosing a domain or an obstacle. -/
theorem thresholds {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L t r : ℝ, 1 < L ∧ 0 < t ∧ 0 < r ∧ 2*r^2 ≤ lower d δ t L ∧
      exp (-t/8) * peak d (t/2) ≤ r^2 := by
  obtain ⟨t, ht, he⟩ := chooseTime d hδ
  have htail : 0 < exp (-t/8) * peak d (t/2) := by unfold peak; positivity
  obtain ⟨L, hL, hcut⟩ := ((eventually_gt_atTop 1).and
    ((truncation_limit hd ht).eventually (gt_mem_nhds htail))).exists
  refine ⟨L, t, _, hL, ht, Real.sqrt_pos.mpr htail, ?_, ?_⟩
  · rw [Real.sq_sqrt htail.le]
    unfold lower
    linarith
  · exact (Real.sq_sqrt htail.le).symm.le

variable {d : ℕ}

/-- Pointwise heat kernel facts needed for the construction. The lower
bound uses one ball about each point of K. -/
def DiagonalBounds (D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (Euc d), IsFiniteVolOpen S → ∀ t : ℝ, 0 < t →
    (∀ x : Euc d, D d S t x ≤ peak d t) ∧
    ∀ K : Set (Euc d), ∀ L δ : ℝ, 0 < L → 0 < δ → TruncatedHalfSpace S K L δ →
    ∀ x ∈ K, lower d δ t L ≤ D d S t x

def proj (U : Set (Euc d)) (w : ℕ → Euc d → ℝ) (f : Euc d → ℝ) : Euc d → ℝ :=
  ∑ i ∈ Finset.range (strictCount U (1/2)), l2Inner f (w i) • w i

/-- Spectral expansion and orthogonal projection from S to the low modes on U.
Here the spectral kernel at all positive times is fixed independently of K. -/
structure FramePair (D : ℝ → Euc d → ℝ) (S U : Set (Euc d))
    (v w : ℕ → Euc d → ℝ) : Prop where
  diagonal : ∀ t : ℝ, 0 < t → ∀ x ∈ S,
    HasSum (fun j => exp (-t * dirichletEig0 S j) * v j x ^ 2) (D t x)
  decomposition : ∀ j, mass (v j - proj U w (v j)) + mass (proj U w (v j)) = 1
  trace : HasSum (fun j => (1 / 2 - dirichletEig0 S j) * mass (proj U w (v j)))
    (riesz U 1 (1 / 2))
  parseval : ∀ j, HasSum (fun i => l2Inner (v i) (proj U w (v j)) ^ 2) (mass (proj U w (v j)))
  residual : ∀ j, HasSum (fun i => l2Inner (v i) (v j - proj U w (v j)) ^ 2)
    (mass (v j - proj U w (v j)))
  symmetry : ∀ j i, l2Inner (v j) (v i - proj U w (v i)) =
    (if j = i then 1 else 0) - l2Inner (v i) (proj U w (v j))

/-- The approximation part of the obstacle argument. Its input uses general
finite sets of modes. The estimates involving heat or a half-space have been
removed from this step. -/
def ApproximateErrors (S U : Set (Euc d)) (v w : ℕ → Euc d → ℝ) : Prop :=
  ∀ I : Finset ℕ, ∃ E : ℝ,
    HasSum (fun j => (1 + dirichletEig0 S j) *
      (∑ i ∈ I, l2Inner (v j) (v i - proj U w (v i)) ^ 2)) E ∧
    ∀ K : Set (Euc d), IsCompact K → K ⊆ S \ U → ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ testFunctions (Set.univ : Set (Euc d)),
      (∀ x ∈ K, 0 ≤ f x ∧ (∑ i ∈ I, v i x ^ 2) < f x ^ 2) ∧ mass f + energy f ≤ E + ε

def FrameInput (D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S U : Set (Euc d), IsFiniteVolOpen S → IsOpen U → U ⊆ S →
    ∃ v w : ℕ → Euc d → ℝ, FramePair (D d S) S U v w ∧ ApproximateErrors S U v w

theorem projectionFrames_of_bounds {D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ}
    (hdg : DiagonalBounds D) (hb : FrameInput D) : ProjectionFrames := by
  intro d hd δ hδ
  have hd' : 1 ≤ d := by omega
  obtain ⟨L, t, r, hL, ht, hr, hlow, htail⟩ := thresholds hd' hδ
  refine ⟨L, t, r, hL, ht, hr, ?_⟩
  intro S U K hS hU hsub hK hKU hball
  obtain ⟨v, w, hv, happ⟩ := hb d hd S U hS hU hsub
  let I := (finite_spectrum hd' hS (1/4)).toFinset
  obtain ⟨E, hE, hcore⟩ := happ I
  have hI (j) : j ∈ I ↔ dirichletEig0 S j ≤ 1/4 := Set.Finite.mem_toFinset _
  refine ⟨v,w,I,E,hI,?_,hv.decomposition,hv.trace,hv.parseval,?_,?_,hE,hcore K hK hKU⟩
  · intro x hx
    have hxS := (hKU hx).1
    have ht' : 0 < t / 2 := half_pos ht
    refine ⟨D d S t x,D d S (t/2) x,hv.diagonal t ht x hxS,?_,hlow.trans
      ((hdg d hd S hS t ht).2 K L δ (zero_lt_one.trans hL) hδ hball x hx),?_⟩
    · convert hv.diagonal (t/2) ht' x hxS using 2 with j
      ring_nf
    · exact (mul_le_mul_of_nonneg_left ((hdg d hd S hS (t/2) ht').1 x) (exp_pos _).le).trans htail
  · intro j hj i hi
    have hne : j ≠ i := by
      rintro rfl
      linarith [(hI j).mp hi]
    simpa only [proj, if_neg hne, zero_sub] using hv.symmetry j i
  · exact hasSum_sum fun i _ => hv.residual i

end Barrier

end Drum
end
