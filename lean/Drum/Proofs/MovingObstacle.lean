-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingCore

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Scaling for A6. Apply the lower estimate at the desired order itself. -/

variable {S U K : Set (Euc d)} {r E σ L δ : ℝ}

theorem dilate_image (hr : 0 < r) (A : Set (Euc d)) :
    dilateSet r A = (fun x => r • x) '' A := by
  ext x
  constructor
  · intro h
    exact ⟨r⁻¹ • x, h, smul_inv_smul₀ hr.ne' _⟩
  · rintro ⟨y, hy, rfl⟩
    change r⁻¹ • r • y ∈ A
    rwa [inv_smul_smul₀ hr.ne']

theorem compact_dilate (hr : 0 < r) (hK : IsCompact K) : IsCompact (dilateSet r K) := by
  rw [dilate_image hr]
  exact hK.image (by fun_prop)

theorem finite_dilate (hr : 0 < r) (hU : IsFiniteVolOpen U) :
    IsFiniteVolOpen (dilateSet r U) := by
  have h : 0 < vol (dilateSet r U) := by
    rw [vol_dilateSet hr]
    exact mul_pos (pow_pos hr _) hU.vol_pos
  exact ⟨hU.1.preimage (show Continuous (fun x : Euc d => r⁻¹ • x) by fun_prop),
    (ENNReal.toReal_pos_iff.mp h).1, (ENNReal.toReal_pos_iff.mp h).2⟩

theorem half_dilate (hr : 0 < r) (hh : TruncatedHalfSpace S K (L / r) δ) :
    TruncatedHalfSpace (dilateSet r S) (dilateSet r K) L (r * δ) := by
  intro x hx
  obtain ⟨n, hn, h⟩ := hh (r⁻¹ • x) hx
  refine ⟨n, hn, ?_⟩
  rintro y ⟨hy, hy'⟩
  apply h
  constructor
  · rw [Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, ← dist_eq_norm]
    exact (div_lt_div_iff_of_pos_right hr).mpr (Metric.mem_ball.mp hy)
  · change -δ < ⟪r⁻¹ • y - r⁻¹ • x, n⟫
    rw [← smul_sub, real_inner_smul_left, inv_mul_eq_div, lt_div_iff₀ hr]
    change -(r * δ) < ⟪y - x, n⟫ at hy'
    linarith

theorem cap_le {v : Euc d → ℝ} (hv : v ∈ testFunctions Set.univ)
    {O : Set (Euc d)} (ho : IsOpen O) (hs : K ⊆ O) (h : ∀ x ∈ O, 1 ≤ v x) :
    cap 1 K ≤ mass v + energy v := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (energy_nonneg _))
  · exact ⟨v, hv, ⟨O, ho, hs, h⟩, by ring⟩

theorem le_cap (hK : IsCompact K) {c : ℝ}
    (h : ∀ v ∈ testFunctions (Set.univ : Set (Euc d)), ∀ O : Set (Euc d), IsOpen O →
      K ⊆ O → (∀ x ∈ O, 1 ≤ v x) → c ≤ mass v + energy v) : c ≤ cap 1 K := by
  apply le_csInf
  · obtain ⟨R, hr, hB⟩ := hK.isBounded.subset_ball_lt 0 (0 : Euc d)
    let b : ContDiffBump (0 : Euc d) := ⟨R, R+1, hr, by linarith⟩
    exact ⟨_, b, ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩,
      ⟨_, Metric.isOpen_ball, hB, fun _ hx =>
        (b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)).ge⟩, rfl⟩
  · rintro _ ⟨v, hv, ⟨O, ho, hs, hv1⟩, rfl⟩
    simpa using h v hv O ho hs hv1

theorem pullback_energy (hr : 0 < r) (u : Euc d → ℝ) :
    mass (u ∘ fun x => r • x) = r⁻¹ ^ d * mass u ∧
    energy (u ∘ fun x => r • x) = r⁻¹ ^ d * (r ^ 2 * energy u) := by
  have hi (f : Euc d → ℝ) : (∫ x, f (r • x)) = r⁻¹ ^ d * ∫ x, f x := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d))
      f (inv_pos.mpr hr).le
    rw [finrank_euclideanSpace_fin, smul_eq_mul, inv_inv] at h
    exact h
  refine ⟨hi (fun x => (u x) ^ 2), ?_⟩
  have hg (x : Euc d) :
      gradSq (u ∘ fun w => r • w) x = r ^ 2 * gradSq u (r • x) := by
    unfold gradSq pd
    rw [Finset.mul_sum]
    have hfd : fderiv ℝ (fun w => u (r • w)) x = r • fderiv ℝ u (r • x) :=
      fderiv_comp_smul r
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((fderiv ℝ (fun w => u (r • w)) x) (EuclideanSpace.single i 1)) ^ 2 = _
    rw [hfd]
    change (r * (fderiv ℝ u (r • x)) (EuclideanSpace.single i 1)) ^ 2 = _
    rw [mul_pow]
  unfold energy
  simp_rw [hg, integral_const_mul]
  rw [hi]
  ring

def capFactor (d : ℕ) (r : ℝ) : ℝ := r ^ d / (1 + r ^ 2)

theorem capFactor_pos (d : ℕ) (hr : 0 < r) : 0 < capFactor d r := by
  unfold capFactor
  positivity

theorem cap_dilate_lower (hr : 0 < r) (hK : IsCompact K) :
    capFactor d r * cap 1 K ≤ cap 1 (dilateSet r K) := by
  apply le_cap (compact_dilate hr hK)
  intro v hv O ho hs h
  let e : Euc d ≃ₜ Euc d :=
    { toFun := fun x => r • x, invFun := fun x => r⁻¹ • x,
      left_inv := inv_smul_smul₀ hr.ne', right_inv := smul_inv_smul₀ hr.ne',
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hv' : (v ∘ fun x => r • x) ∈ testFunctions Set.univ :=
    ⟨hv.1.comp (by fun_prop), hv.2.1.comp_homeomorph e, subset_univ _⟩
  rw [dilate_image hr] at hs
  have hb := cap_le (K := K) hv' (ho.preimage e.continuous)
    (fun x hx => hs ⟨x, hx, rfl⟩) (fun x hx => h _ hx)
  rw [(pullback_energy hr v).1, (pullback_energy hr v).2] at hb
  refine (mul_le_mul_of_nonneg_left hb (capFactor_pos _ hr).le).trans ?_
  have hm : 0 ≤ mass v := integral_nonneg fun _ => sq_nonneg _
  unfold capFactor
  rw [inv_pow, ← mul_add, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [energy_nonneg v, mul_nonneg (sq_nonneg r) hm]

theorem riesz_dilate_energy (hE : 0 < E) (hσ : 0 < σ) (hU : IsFiniteVolOpen U) :
    riesz (dilateSet (Real.sqrt E) U) σ 1 = (E⁻¹) ^ σ * riesz U σ E := by
  have hr := Real.sqrt_pos.mpr hE
  have hn {A : Set (Euc d)} (h : IsFiniteVolOpen A) : A ≠ ∅ := by
    rintro rfl
    simpa using h.2.1
  simp only [riesz, ite_eq_right hσ.ne', rieszMean, ite_eq_right (hn hU),
    ite_eq_right (hn (finite_dilate hr hU))]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [dirichletEig0_dilateSet hr, zpow_neg, zpow_two, Real.mul_self_sqrt hE.le,
    ← Real.mul_rpow (inv_pos.mpr hE).le (le_max_right _ _),
    mul_max_of_nonneg _ _ (inv_pos.mpr hE).le, mul_sub, inv_mul_cancel₀ hE.ne', mul_zero]

/-- The A5 lower bound at energy one implies the normalized gap at any energy. -/
theorem obstacle_gap (ho : Obstacle) (hd : 2 ≤ d) (hδ : 0 < δ)
    (hE : 0 < E) (hσ : 0 < σ) :
    ∃ L c : ℝ, 1 < L ∧ 0 < c ∧ ∀ S U K : Set (Euc d), IsFiniteVolOpen S →
      IsFiniteVolOpen U → U ⊆ S → IsCompact K → K ⊆ S \ U →
      TruncatedHalfSpace S K L δ →
      c * cap 1 K ≤ riesz S σ E - riesz U σ E := by
  let r := Real.sqrt E
  have hr : 0 < r := Real.sqrt_pos.mpr hE
  obtain ⟨L, b, _, hb, h⟩ := (ho d hd).1 (r * δ) (mul_pos hr hδ)
  let A := b * σ * (2:ℝ) ^ (-max (σ - 1) 0) * capFactor d r
  have hp : 0 < (E⁻¹) ^ σ := by positivity
  refine ⟨max 2 (L / r), A / (E⁻¹) ^ σ, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    div_pos (by unfold A; have := capFactor_pos d hr; positivity) hp, ?_⟩
  intro S U K hS hU hu hK hk hh
  have hh' : TruncatedHalfSpace S K (L / r) δ := by
    intro x hx
    obtain ⟨n, hn, hn'⟩ := hh x hx
    exact ⟨n, hn, (Set.inter_subset_inter (Metric.ball_subset_ball (le_max_right _ _)) (Subset.refl _)).trans hn'⟩
  have H := h _ _ _ (finite_dilate hr hS) (finite_dilate hr hU).1
    (fun _ hy => hu hy) (compact_dilate hr hK) (fun _ hy => hk hy)
    (half_dilate hr hh') σ hσ
  unfold obstacleCost at H
  rw [riesz_dilate_energy hE hσ hS, riesz_dilate_energy hE hσ hU, ← mul_sub] at H
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ ((E⁻¹)^σ)]
  refine le_trans ?_ H
  unfold A
  rw [mul_assoc _ (capFactor d r)]
  exact mul_le_mul_of_nonneg_left (cap_dilate_lower hr hK) (by positivity)

end Moving
end Drum
end
