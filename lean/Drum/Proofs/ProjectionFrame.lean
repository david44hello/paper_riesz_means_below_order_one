-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionCompact

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Producing a finite orthonormal family by the min–max principle

The lower estimate only uses an upper bound on each mode energy.
At rank j impose j real orthogonality constraints in an approximate
(j+1)-dimensional min–max space and pass to a weak form limit. -/

theorem liftMass (v : testFunctions U) : ‖low (liftCore U v)‖ ^ 2 = mass v.val := by
  rw [← squareEq, (mass_eq_fourier v.property).2]
  apply integral_congr_ae
  filter_upwards [lowOf (liftEncodes v)] with ξ h
  rw [h]
  rfl

theorem liftNorm (v : testFunctions U) :
    ‖liftCore U v‖ ^ 2 = mass v.val + energy v.val := by
  obtain ⟨hi, he⟩ := mass_eq_fourier v.property
  obtain ⟨hi', he'⟩ := energy_eq_fourier v.property
  rw [← squareEq, he, he', ← integral_add hi hi']
  apply integral_congr_ae
  filter_upwards [liftEncodes v] with ξ h
  rw [h, Wnorm, add_mul, one_mul]
  rfl

theorem coreMassPos {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (h : v ≠ 0) :
    0 < mass v := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  have hs : HasCompactSupport (fun x => v x ^ 2) :=
    hv.2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  exact (hv.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hs (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

theorem approxMode (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (b : ℕ → H d)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ m ∈ form U, ‖low m‖ ^ 2 = 1 ∧
      ‖m‖ ^ 2 ≤ 1 + dirichletEig0 U j + ε ∧ ∀ i < j, ⟪low (b i), low m⟫ = 0 := by
  have hne : U.Nonempty := nonempty_of_measure_ne_zero hU.2.1.ne'
  have hlt : dirichletEig0 U j < dirichletEig0 U j + ε := lt_add_of_pos_right _ he
  obtain ⟨r, ⟨V, hV, hdim, hbd⟩, hr⟩ :=
    exists_lt_of_csInf_lt (eigSet_nonempty hd hU.1 hne j) hlt
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let inc := Submodule.inclusion hV
  let L : V →ₗ[ℝ] (Fin j → ℝ) :=
    LinearMap.pi fun i : Fin j =>
      (innerSL ℝ (low (b i))).toLinearMap.comp
        ((lowL d).toLinearMap.comp ((liftCore U).comp inc))
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro heq
    have hdim' := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp heq)
    simp [hdim] at hdim'
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let v := inc u
  have hv0 : v.val ≠ 0 := fun h => hu0 (Subtype.ext h)
  have hm := coreMassPos v.property hv0
  have hq : energy v.val ≤ r * mass v.val := hbd u.val u.property
  have hv : liftCore U v ∈ form U :=
    subset_closure (LinearMap.mem_range_self _ v)
  let c := (Real.sqrt (mass v.val))⁻¹
  have hc : ‖c‖ ^ 2 = (mass v.val)⁻¹ := by
    rw [Real.norm_eq_abs, sq_abs]
    unfold c
    rw [inv_pow, Real.sq_sqrt hm.le]
  have hlo : low (c • liftCore U v) = c • low (liftCore U v) := (lowL d).map_smul c _
  refine ⟨c • liftCore U v, (form U).smul_mem c hv, ?_, ?_, ?_⟩
  · rw [hlo, norm_smul, mul_pow, hc, liftMass, inv_mul_cancel₀ hm.ne']
  · rw [norm_smul, mul_pow, hc, liftNorm, ← div_eq_inv_mul, div_le_iff₀ hm]
    nlinarith only [hq, mul_lt_mul_of_pos_right hr hm]
  · intro i hi
    rw [hlo, real_inner_smul_right]
    have hz : ⟪low (b i), low (liftCore U v)⟫ = 0 := congrFun (LinearMap.mem_ker.mp hu) ⟨i,hi⟩
    rw [hz, mul_zero]

theorem nextMode (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (b : ℕ → H d) (j : ℕ) :
    ∃ m ∈ form U, ‖low m‖ ^ 2 = 1 ∧
      ‖m‖ ^ 2 ≤ 1 + dirichletEig0 U j ∧ ∀ i < j, ⟪low (b i), low m⟫ = 0 := by
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hε (n) : 0 < ε n := by unfold ε; positivity
  have hε' : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hm hb ho using fun n => approxMode hd hU b j (hε n)
  let C := 1 + dirichletEig0 U j + 1
  have hC : 0 ≤ C := by unfold C; linarith [dirichletEig0_nonneg U j]
  have hbound (n : ℕ) : ‖f n‖ ^ 2 ≤ C := by
    exact (hb n).trans (add_le_add le_rfl
      ((div_le_one (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr (by simp)))
  obtain ⟨m, a, ha, hl⟩ := weakSubseq f (Real.sqrt C) (fun n =>
    le_of_sq_le_sq (by rw [Real.sq_sqrt hC]; exact hbound n) (Real.sqrt_nonneg _))
  refine ⟨m, form_weak (fun n => hf (a n)) hl,
    weakMass hd hU (fun n => hf (a n)) hl (fun n => hm (a n)) hC
      (fun n => hbound (a n)), ?_, ?_⟩
  · apply hl.lower (b := fun n => 1 + dirichletEig0 U j + ε (a n)) (fun n => hb (a n))
    simpa using (tendsto_const_nhds (x := 1 + dirichletEig0 U j)).add
      (hε'.comp ha.tendsto_atTop)
  · intro i hij
    have ht : Tendsto (fun n => ⟪low (b i), low (f (a n))⟫) atTop
        (𝓝 ⟪low (b i), low m⟫) :=
      hl ((innerSL ℝ (low (b i))).comp (lowL d))
    exact tendsto_nhds_unique ht
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ho (a n) i hij).symm))

theorem makeFamily (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (N : ℕ) :
    ∃ b : ℕ → H d, ∀ j < N, b j ∈ form U ∧ ‖low (b j)‖ ^ 2 = 1 ∧
      ‖b j‖ ^ 2 ≤ 1 + dirichletEig0 U j ∧ ∀ i < j, ⟪low (b i), low (b j)⟫ = 0 := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨m,hm,h1,h2,h3⟩ := nextMode hd hU b n
    refine ⟨Function.update b n m, ?_⟩
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with he | hl
    · subst j
      rw [Function.update_self]
      exact ⟨hm,h1,h2,fun i hi => by rw [Function.update_of_ne hi.ne]; exact h3 i hi⟩
    · rw [Function.update_of_ne hl.ne]
      obtain ⟨h0,h1,h2,h3⟩ := hb j hl
      exact ⟨h0,h1,h2,fun i hi => by rw [Function.update_of_ne (hi.trans hl).ne]; exact h3 i hi⟩

/-- The real and complex inner products coincide on the form closure. -/
theorem lowReal (hU : IsFiniteVolOpen U) {m n : H d} (hm : m ∈ form U) (hn : n ∈ form U) :
    inner ℂ (low m) (low n) = (⟪low m, low n⟫ : ℂ) := by
  let G := fun ξ => conj (profile hU m ξ) * profile hU n ξ
  have he : inner ℂ (low m) (low n) = ∫ ξ, G ξ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [profileAE hU hm, profileAE hU hn] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have hconj : conj (inner ℂ (low m) (low n)) = inner ℂ (low m) (low n) := by
    rw [he, ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self G]
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by
      simp [G, profileReal hU hm, profileReal hU hn]
  have hRe : ⟪low m, low n⟫ = (inner ℂ (low m) (low n)).re := by
    have h1 := norm_add_sq (𝕜 := ℂ) (low m) (low n)
    change _ = ‖low m‖ ^ 2 + 2 * (inner ℂ (low m) (low n)).re + ‖low n‖ ^ 2 at h1
    linarith only [h1, norm_add_sq_real (low m) (low n)]
  rw [hRe]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

theorem orthIntegral (hU : IsFiniteVolOpen U) {T : Finset ℕ} {b : ℕ → H d}
    (hm : ∀ j ∈ T, b j ∈ form U)
    (ho : ∀ i ∈ T, ∀ j ∈ T, ⟪low (b i), low (b j)⟫ = if i = j then 1 else 0)
    (c : ℕ → ℂ) :
    (∫ p, ‖∑ j ∈ T, c j * profile hU (b j) p‖ ^ 2) = ∑ j ∈ T, ‖c j‖ ^ 2 := by
  let F := fun j => c j • low (b j)
  have he (j : ℕ) (hj : j ∈ T) :
      (F j : Euc d → ℂ) =ᵐ[volume] (fun p => c j * profile hU (b j) p) := by
    filter_upwards [Lp.coeFn_smul (c j) (low (b j)), profileAE hU (hm j hj)] with p hp hq
    simp only [F, hp, Pi.smul_apply, hq, smul_eq_mul]
  have ha : (∫ p, ‖∑ j ∈ T, c j * profile hU (b j) p‖ ^ 2) = ‖∑ j ∈ T, F j‖ ^ 2 := by
    rw [← squareEq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_finsetSum T F, (ae_ball_iff T.countable_toSet).mpr he] with p hp hq
    rw [hp, Finset.sum_apply]
    congr 2
    exact Finset.sum_congr rfl fun j hj => (hq j hj).symm
  rw [ha]
  apply Complex.ofReal_injective
  have hs : ((‖∑ j ∈ T, F j‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (∑ j ∈ T, F j) (∑ j ∈ T, F j) := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j ∈ T, F j)).symm
  rw [hs, Complex.ofReal_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sum_inner, Finset.sum_eq_single_of_mem j hj]
  · unfold F
    rw [inner_smul_left, inner_smul_right, lowReal hU (hm j hj) (hm j hj), ho _ hj _ hj]
    simp [Complex.conj_mul']
  · intro i hi hij
    unfold F
    rw [inner_smul_left, inner_smul_right, lowReal hU (hm i hi) (hm j hj), ho _ hi _ hj]
    simp [hij]

end Projection

end Drum
end
