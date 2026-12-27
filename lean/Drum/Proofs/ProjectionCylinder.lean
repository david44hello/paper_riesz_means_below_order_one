-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionChord
public import Drum.Proofs.Sea

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## From the ball to the chord by cylindrical coordinates -/

theorem ballMass (hd : 1 ≤ d) {E : ℝ} (hE : 0 < E) :
    (∫ p : Euc d, inside E p) = L d E := by
  obtain ⟨_, _, _, _, he⟩ := seaIdentities_proof d hd E hE
  refine Eq.trans ?_ he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := inside E) (s := Trial.sea d E) (by
      intro p hp
      change ¬kinetic p < E at hp
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hp)))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (seaIdentities_proof d hd E hE).1.measurableSet] with p hp
  exact max_eq_left (sub_nonneg.mpr (le_of_lt hp))

abbrev Perp (e : Euc d) := (ℝ ∙ e)ᗮ

theorem perpDim {e : Euc d} (he : ‖e‖ = 1) :
    Module.finrank ℝ (Perp e) + 1 = d := by
  have hne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, finrank_euclideanSpace, Fintype.card_fin, add_comm] at h
  exact h

theorem perpOrtho {e : Euc d} (y : Perp e) : ⟪(y : Euc d), e⟫ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp y.property _ (Submodule.mem_span_singleton_self e)

theorem perpNorm {e : Euc d} (he : ‖e‖ = 1) (y : Perp e) (t : ℝ) :
    ‖(y : Euc d) + t • e‖ ^ 2 = ‖y‖ ^ 2 + t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, perpOrtho, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs, mul_zero, mul_zero, add_zero]
  rfl

def axes (e : Euc d) (R : ℝ) : (Perp e × ℝ) →ₗ[ℝ] Euc d where
  toFun z := R • ((z.1 : Euc d) + z.2 • e)
  map_add' := by
    intro u v
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, smul_add]
    abel
  map_smul' := by
    intro t z
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]
    module

theorem axesInj {e : Euc d} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) :
    Function.Injective (axes e R) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y,t⟩ h
  change R • ((y:Euc d)+t • e) = 0 at h
  have hz := (smul_eq_zero.mp h).resolve_left hR.ne'
  have ht := perpNorm he y t
  rw [hz, norm_zero] at ht
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [norm_nonneg y, sq_nonneg t]))
    (by dsimp; nlinarith [sq_nonneg ‖y‖])

def coord {e : Euc d} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) :
    (Perp e × ℝ) ≃L[ℝ] Euc d :=
  (LinearEquiv.ofInjectiveOfFinrankEq (axes e R) (axesInj he hR) (by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
    exact perpDim he)).toContinuousLinearEquiv

/-- The constant Jacobian is immaterial because the integral is centered. -/
theorem coordZero {e : Euc d} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    {F : Euc d → ℝ} (hi : Integrable F)
    (hz : (∫ y : Perp e, ∫ t : ℝ, F (R • ((y : Euc d) + t • e))
      ∂volume ∂Measure.addHaar) = 0) : (∫ p, F p) = 0 := by
  let μ : Measure (Perp e × ℝ) := Measure.addHaar.prod volume
  let L := coord he hR
  let ν := μ.map L
  let _ : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  let c := ν.addHaarScalarFactor (volume : Measure (Euc d))
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have heq : ν = (c : ℝ≥0∞) • (volume : Measure (Euc d)) := by
    simpa only [ENNReal.smul_def] using
      (Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (Euc d)))
  have hi' : Integrable F ν := by
    rw [heq]
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mpr hi
  let l := L.toHomeomorph.toMeasurableEquiv
  have hm : Integrable (F ∘ l) μ := (integrable_map_equiv l _).mp hi'
  have hv : (∫ p, F p ∂ν) = 0 := by
    change (∫ p, F p ∂μ.map l) = 0
    rw [integral_map_equiv]
    exact (integral_prod _ hm).trans hz
  rw [heq, integral_smul_measure, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (ENNReal.toReal_pos
    (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).ne'

theorem perpZero {e : Euc d} (he : ‖e‖ = 1) (δ : ℝ) :
    (∫ y : Perp e, transverse δ (1-multiplier d δ) ‖y‖ ∂Measure.addHaar) = 0 := by
  have hr := perpDim he
  let n := Module.finrank ℝ (Perp e)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hsub : Subsingleton (Perp e) := not_nontrivial_iff_subsingleton.mp
      (fun ht => (Module.finrank_pos_iff.mpr ht).ne' hn)
    have hd : d = 1 := by rw [← hr, show Module.finrank ℝ (Perp e) = 0 from hn]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun y => ?_
    rw [Subsingleton.elim y (0 : Perp e)]
    simp [transverse, hd, multiplier, chordAt]
  · have : Nontrivial (Perp e) := Module.finrank_pos_iff.mp hn
    have ht : (d:ℝ) = (n:ℝ)+1 := by exact_mod_cast hr.symm
    rw [integral_fun_norm_addHaar Measure.addHaar, ht]
    simp only [smul_eq_mul]
    have h := transverseZero hn δ
    dsimp only [n] at h ⊢
    rw [h, mul_zero, smul_zero]

theorem along {e : Euc d} (he : ‖e‖ = 1) {E : ℝ} (hE : 0 < E)
    (y : Perp e) (t : ℝ) :
    kinetic ((Real.sqrt E / (2*Real.pi)) • ((y : Euc d) + t • e)) =
      E * (‖y‖^2+t^2) := by
  unfold kinetic
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    mul_div_cancel₀ _ (by positivity), mul_pow, Real.sq_sqrt hE.le, perpNorm he]

theorem direction (hd : 1 ≤ d) (ξ : Euc d) :
    ∃ e : Euc d, ‖e‖ = 1 ∧ ‖ξ‖ • e = ξ := by
  by_cases hx : ξ = 0
  · subst ξ
    refine ⟨EuclideanSpace.single ⟨0,hd⟩ (1:ℝ), ?_, by simp⟩
    simp
  · have hl := norm_pos_iff.mpr hx
    exact ⟨‖ξ‖⁻¹ • ξ, by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le,
      inv_mul_cancel₀ hl.ne'], smul_inv_smul₀ hl.ne' _⟩

def centered (E c : ℝ) (ξ p : Euc d) :=
  diff c (inside E p) (outside E (p+ξ))

theorem centeredLine {e ξ : Euc d} (he : ‖e‖ = 1) (hξ : ‖ξ‖ • e = ξ)
    {E : ℝ} (hE : 0 < E) (c : ℝ) (y : Perp e) (t : ℝ) :
    centered E c ξ ((Real.sqrt E / (2*Real.pi)) • ((y : Euc d) + t • e)) =
      E * line (2*Real.pi*‖ξ‖/Real.sqrt E) c (1-‖y‖^2) t := by
  let R := Real.sqrt E / (2 * Real.pi)
  let δ := 2 * Real.pi * ‖ξ‖ / Real.sqrt E
  have hR : R*δ = ‖ξ‖ := by unfold R δ; field_simp
  have hshift : R • ((y : Euc d) + t • e) + ξ =
      R • ((y : Euc d) + (t+δ) • e) := by
    rw [add_smul, ← add_assoc, smul_add R _ (δ • e), smul_smul, hR, hξ]
  unfold centered inside outside
  rw [hshift, along he hE, along he hE]
  unfold line
  rw [← diffScale hE, mul_max_of_nonneg _ _ hE.le, mul_max_of_nonneg _ _ hE.le,
    mul_zero]
  unfold δ
  congr 2 <;> ring

theorem centeredInt (hd : 1 ≤ d) {E : ℝ} (hE : 0 < E) (c : ℝ) (ξ : Euc d) :
    Integrable (centered E c ξ) := by
  have hi := Integrable.of_integral_ne_zero ((ballMass hd hE).trans_ne (Lpos d hE).ne')
  have hj : Integrable (fun p => debit (inside E p) (outside E (p+ξ))) := by
    refine hi.mono' (Measurable.aestronglyMeasurable (by
      unfold debit inside outside kinetic; fun_prop)) (Eventually.of_forall ?_)
    intro p
    have h := debitBounds (show 0 ≤ inside E p from le_max_right _ _)
      (show 0 ≤ outside E (p+ξ) from le_max_right _ _)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  exact hj.sub (hi.const_mul c)

theorem centeredZero (hd : 1 ≤ d) {E : ℝ} (hE : 0 < E) (ξ : Euc d) :
    (∫ p, centered E (1-multiplier d (2*Real.pi*‖ξ‖/Real.sqrt E)) ξ p) = 0 := by
  obtain ⟨e, he, hξ⟩ := direction hd ξ
  apply coordZero he (by positivity : 0 < Real.sqrt E / (2 * Real.pi))
    (centeredInt hd hE _ ξ)
  have hδ : 0 ≤ 2*Real.pi*‖ξ‖/Real.sqrt E := by positivity
  simp_rw [centeredLine he hξ hE, integral_const_mul, lineAll hδ]
  rw [perpZero he, mul_zero]

/-- Both scalar momentum integrals, including the shift formula in §2. -/
theorem ballLaw (d : ℕ) (hd : 1 ≤ d) : BallLaw d := by
  refine ⟨fun _ hE => ballMass hd hE, ?_⟩
  intro E hE ξ
  let T := multiplier d (2*Real.pi*‖ξ‖/Real.sqrt E)
  have hi := Integrable.of_integral_ne_zero ((ballMass hd hE).trans_ne (Lpos d hE).ne')
  have he (p : Euc d) :
      transfer (inside E p) (outside E (p+ξ)) =
        T * inside E p - centered E (1-T) ξ p := by
    rw [transferDebit (show 0 ≤ inside E p from le_max_right _ _)
      (show 0 ≤ outside E (p+ξ) from le_max_right _ _)]
    unfold centered diff
    ring
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) (centeredInt hd hE _ ξ),
    integral_const_mul, ballMass hd hE]
  unfold T
  rw [centeredZero hd hE, sub_zero, mul_comm]

end Projection

end Drum
end
