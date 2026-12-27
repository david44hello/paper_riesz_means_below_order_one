-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-- Zoom by the reciprocal of the boundary layer thickness. -/
def zoom (U : Set (Euc d)) (h : ℝ) := dilateSet h⁻¹ U

@[simp] theorem mem_zoom {x : Euc d} : x ∈ zoom U h ↔ h • x ∈ U := by
  simp [zoom, dilateSet]

theorem vol_zoom (hh : 0 < h) (U : Set (Euc d)) :
    vol (zoom U h) = (h ^ d)⁻¹ * vol U := by
  rw [zoom, vol_dilateSet (inv_pos.mpr hh), inv_pow]

theorem isFiniteVolOpen_zoom (hU : IsFiniteVolOpen U) (hh : 0 < h) :
    IsFiniteVolOpen (zoom U h) := by
  have hv : 0 < vol (zoom U h) := (vol_zoom hh U).symm ▸
    mul_pos (inv_pos.mpr (pow_pos hh d)) hU.vol_pos
  refine ⟨?_, ENNReal.toReal_pos_iff.mp hv⟩
  exact hU.1.preimage ((continuous_const (y := (h⁻¹)⁻¹)).smul continuous_id)

theorem shiftGap_zoom (hh : 0 < h) (U : Set (Euc d)) (q : Euc d) :
    shiftGap (zoom U h) q = (h ^ d)⁻¹ * shiftGap U (h • q) := by
  unfold shiftGap
  rw [← vol_zoom hh]
  congr 1
  ext x
  simp only [mem_zoom, mem_union, Set.mem_sdiff, translateSet, mem_ofPred_eq, smul_sub]

theorem translation_zoom (hh : 0 < h) (U : Set (Euc d)) (r : ℝ) :
    translation (zoom U h) r = (h ^ d)⁻¹ * h * translation U (h * r) := by
  unfold translation
  dsimp only
  simp_rw [shiftGap_zoom hh, smul_smul, integral_const_mul]
  rw [mul_assoc h r, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  field_simp

theorem sizeAtOne_zoom (hh : 0 < h) (U : Set (Euc d)) :
    sizeAtOne (zoom U h) = (h ^ d)⁻¹ * h * translation U h := by
  rw [sizeAtOne, translation_zoom hh, mul_one]

theorem eig_zoom (hh : 0 < h) (U : Set (Euc d)) (k : ℕ) :
    dirichletEig0 (zoom U h) k = h ^ 2 * dirichletEig0 U k := by
  rw [zoom, dirichletEig0_dilateSet (inv_pos.mpr hh), zpow_neg, zpow_two,
    ← sq, inv_pow, inv_inv]

theorem zoom_ne_empty (hh : 0 < h) (hU : IsFiniteVolOpen U) : zoom U h ≠ ∅ := by
  have hv := (isFiniteVolOpen_zoom hU hh).2.1
  intro he
  simp [he] at hv

theorem rpow_sq_half (hh : 0 < h) (d : ℕ) :
    (h ^ 2) ^ ((d : ℝ) / 2) = h ^ d := by
  rw [← Real.rpow_natCast_mul hh.le, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_natCast]

theorem predict_zoom (hh : 0 < h) (U : Set (Euc d)) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    predict (zoom U h) x = h ^ 2 * predict U x := by
  unfold predict
  rw [vol_zoom hh]
  have he : x / (weylConst 0 d * ((h ^ d)⁻¹ * vol U)) =
      h ^ d * (x / (weylConst 0 d * vol U)) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [he, Real.mul_rpow (pow_pos hh d).le (div_nonneg hx (mul_nonneg
    (weylConst_pos le_rfl d).le (show 0 ≤ vol U from ENNReal.toReal_nonneg))), ← Real.rpow_natCast_mul hh.le,
    mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0), Real.rpow_two]

theorem traceLoss_zoom (hh : 0 < h) (hU : IsFiniteVolOpen U) {t : ℝ} (ht : 0 ≤ t) :
    traceLoss (zoom U h) t = (h ^ d)⁻¹ * traceLoss U (h ^ 2 * t) := by
  have hn : U ≠ ∅ := by
    intro he
    have hv := hU.2.1
    simp [he] at hv
  have htr : heatTrace (zoom U h) t = heatTrace U (h ^ 2 * t) := by
    unfold heatTrace
    rw [ite_eq_right (zoom_ne_empty hh hU), ite_eq_right hn]
    refine tsum_congr fun k => ?_
    rw [eig_zoom hh]
    congr 1
    ring
  unfold traceLoss
  rw [vol_zoom hh, htr, show 4 * Real.pi * (h ^ 2 * t) = h ^ 2 * (4 * Real.pi * t) by ring,
    Real.mul_rpow (sq_nonneg _) (by positivity), rpow_sq_half hh, mul_sub]
  field_simp

theorem rieszMean_zoom (hh : 0 < h) (hU : IsFiniteVolOpen U) (σ E : ℝ) :
    rieszMean σ (zoom U h) E = (h ^ 2) ^ σ * rieszMean σ U ((h ^ 2)⁻¹ * E) := by
  have hn : U ≠ ∅ := by
    intro he
    have hv := hU.2.1
    simp [he] at hv
  unfold rieszMean
  rw [ite_eq_right (zoom_ne_empty hh hU), ite_eq_right hn, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [eig_zoom hh, ← Real.mul_rpow (sq_nonneg _) (le_max_right _ _),
    mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero, mul_sub,
    mul_inv_cancel_left₀ (pow_ne_zero 2 hh.ne')]

theorem deficit_zoom (hh : 0 < h) (hU : IsFiniteVolOpen U) {σ : ℝ} (hσ : 0 < σ) :
    deficit (zoom U h) σ 1 = (h ^ d)⁻¹ * deficit U σ (h ^ 2)⁻¹ := by
  unfold deficit riesz
  rw [vol_zoom hh, ite_eq_right hσ.ne', ite_eq_right hσ.ne', rieszMean_zoom hh hU, mul_one,
    Real.one_rpow, mul_one, Real.inv_rpow (sq_nonneg _), Real.rpow_add (sq_pos_of_pos hh),
    rpow_sq_half hh, mul_sub]
  have hw := weylConst_pos hσ.le d
  field_simp

/-! ### Change of variables on open sets and the Gaussian threshold -/

theorem zoom_isOpen (hU : IsOpen U) (h : ℝ) : IsOpen (zoom U h) :=
  hU.preimage ((continuous_const (y := (h⁻¹)⁻¹)).smul continuous_id)

theorem zoom_inv (hh : 0 < h) (U : Set (Euc d)) : zoom (zoom U h) h⁻¹ = U := by
  ext x
  rw [mem_zoom, mem_zoom, smul_inv_smul₀ hh.ne']

theorem integral_zoom (hh : 0 < h) (f : Euc d → ℝ) :
    (∫ x, f (h • x)) = (h ^ d)⁻¹ * ∫ x, f x := by
  have he := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d))
    f (inv_pos.mpr hh).le
  rw [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv] at he
  exact he

theorem setIntegral_zoom (hh : 0 < h) (hU : IsOpen U) (f : Euc d → ℝ) :
    (∫ x in zoom U h, f (h • x)) = (h ^ d)⁻¹ * ∫ x in U, f x := by
  rw [← integral_indicator (zoom_isOpen hU h).measurableSet,
    ← integral_indicator hU.measurableSet, ← integral_zoom hh]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : h • x ∈ U <;> simp [hx]

theorem gaussianAverage_zoom (hh : 0 < h) (hU : IsOpen U) (x : Euc d) :
    gaussianAverage (zoom U h) 1 x = gaussianAverage U h (h • x) := by
  have he := setIntegral_zoom hh hU
    (fun y => Real.exp (-(‖h • x - y‖ ^ 2) / (2 * h ^ 2)))
  have hn (y : Euc d) : -(‖h • x - h • y‖ ^ 2) / (2 * h ^ 2) =
      -(‖x - y‖ ^ 2) / (2 * (1 : ℝ) ^ 2) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hn] at he
  unfold gaussianAverage
  rw [he, mul_one, mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem cracks_zoom (hh : 0 < h) (hU : IsOpen U) (τ : ℝ) :
    cracks (zoom U h) 1 τ = zoom (cracks U h τ) h := by
  ext x
  simp only [cracks, mem_zoom, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, gaussianAverage_zoom hh hU]

/-- Pull a test function back along the map from the rescaled domain to U. -/
def pull (h : ℝ) (v : Euc d → ℝ) : Euc d → ℝ := fun x => v (h • x)

theorem pull_inv (hh : 0 < h) (v : Euc d → ℝ) : pull h (pull h⁻¹ v) = v := by
  funext x
  simp only [pull, inv_smul_smul₀ hh.ne']

theorem pull_mem (hh : 0 < h) {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    pull h v ∈ testFunctions (zoom U h) := by
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc d => h • x) :=
    (contDiff_const (c := h)).smul contDiff_id
  let e : Euc d ≃ₜ Euc d :=
    { toFun := fun x => h • x, invFun := fun x => h⁻¹ • x,
      left_inv := inv_smul_smul₀ hh.ne', right_inv := smul_inv_smul₀ hh.ne',
      continuous_toFun := hg.continuous, continuous_invFun := (continuous_const (y := h⁻¹)).smul continuous_id }
  exact ⟨hv.1.comp hg, hv.2.1.comp_homeomorph e, fun x hx =>
    mem_zoom.mpr (hv.2.2 (tsupport_comp_subset_preimage v hg.continuous hx))⟩

theorem mass_pull (hh : 0 < h) (v : Euc d → ℝ) :
    mass (pull h v) = (h ^ d)⁻¹ * mass v :=
  integral_zoom hh (fun x => v x ^ 2)

theorem pd_pull (h : ℝ) (v : Euc d → ℝ) (i : Fin d) (x : Euc d) :
    pd i (pull h v) x = h * pd i v (h • x) := by
  unfold pd pull
  rw [fderiv_comp_smul]
  rfl

theorem energy_pull (hh : 0 < h) (v : Euc d → ℝ) :
    energy (pull h v) = (h ^ d)⁻¹ * (h ^ 2 * energy v) := by
  have he (x : Euc d) : gradSq (pull h v) x = h ^ 2 * gradSq v (h • x) := by
    simp only [gradSq, pd_pull, mul_pow, Finset.mul_sum]
  unfold energy
  simp_rw [he, integral_const_mul, integral_zoom hh]
  ring

theorem cost_pull (hh : 0 < h) (hU : IsOpen U) (v : Euc d → ℝ) (t : ℝ) :
    cost (zoom U h) t (pull h v) = (h ^ d)⁻¹ * cost U (h ^ 2 * t) v := by
  unfold cost
  rw [energy_pull hh, ← show (∫ x in zoom U h, (1 - v (h • x)) ^ 2) =
    ∫ x in zoom U h, (1 - pull h v x) ^ 2 from rfl,
    setIntegral_zoom hh hU (fun y => (1 - v y) ^ 2)]
  ring

open scoped Pointwise in
theorem loss_zoom (hh : 0 < h) (hU : IsOpen U) (t : ℝ) :
    loss (zoom U h) t = (h ^ d)⁻¹ * loss U (h ^ 2 * t) := by
  unfold loss
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (inv_pos.mpr (pow_pos hh d)).le]
  congr 1
  ext c
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hw := pull_mem (inv_pos.mpr hh) (show v ∈ testFunctions (zoom U h) from hv)
    rw [zoom_inv hh] at hw
    refine ⟨_, ⟨_, hw, rfl⟩, ?_⟩
    dsimp only
    rw [smul_eq_mul, ← cost_pull hh hU, pull_inv hh]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, pull_mem hh hv, cost_pull hh hU v t⟩

def Admissible (K : Set (Euc d)) (v : Euc d → ℝ) : Prop :=
  v ∈ testFunctions univ ∧ ∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ v x

theorem pull_admissible (hh : 0 < h) {K : Set (Euc d)} {v : Euc d → ℝ}
    (hv : Admissible K v) : Admissible (zoom K h) (pull h v) := by
  obtain ⟨ht, O, ho, hko, hv⟩ := hv
  have he : zoom (univ : Set (Euc d)) h = univ := by ext; simp
  have hm := pull_mem hh ht
  rw [he] at hm
  exact ⟨hm, zoom O h, zoom_isOpen ho h, fun _ hx => mem_zoom.mpr (hko (mem_zoom.mp hx)),
    fun _ hx => hv _ (mem_zoom.mp hx)⟩

theorem cap_pull (hh : 0 < h) (v : Euc d → ℝ) :
    mass (pull h v) + 1 ^ 2 * energy (pull h v) =
    (h ^ d)⁻¹ * (mass v + h ^ 2 * energy v) := by
  rw [mass_pull hh, energy_pull hh, one_pow, one_mul, mul_add]

open scoped Pointwise in
/-- Exact capacity scaling, including sets with no admissible test. -/
theorem cap_zoom (hh : 0 < h) (K : Set (Euc d)) :
    cap 1 (zoom K h) = (h ^ d)⁻¹ * cap h K := by
  unfold cap
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (inv_pos.mpr (pow_pos hh d)).le]
  congr 1
  ext c
  constructor
  · rintro ⟨v, ht, ho, rfl⟩
    have hw := pull_admissible (inv_pos.mpr hh) (show Admissible (zoom K h) v from ⟨ht, ho⟩)
    rw [zoom_inv hh] at hw
    refine ⟨_, ⟨_, hw.1, hw.2, rfl⟩, ?_⟩
    dsimp only
    rw [smul_eq_mul, ← cap_pull hh, pull_inv hh]
  · rintro ⟨_, ⟨v, ht, ho, rfl⟩, rfl⟩
    have hw := pull_admissible hh (show Admissible K v from ⟨ht, ho⟩)
    exact ⟨_, hw.1, hw.2, (cap_pull hh v).symm⟩

theorem crackCost_zoom (hh : 0 < h) (hU : IsOpen U) (τ : ℝ) :
    crackCost (zoom U h) 1 τ = (h ^ d)⁻¹ * crackCost U h τ := by
  rw [crackCost, cracks_zoom hh hU, cap_zoom hh]
  rfl

end Fixed
end Drum
end
