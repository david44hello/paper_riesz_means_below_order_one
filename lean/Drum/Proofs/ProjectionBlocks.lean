-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionCutoff

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## The two-block Fourier identity at one cutoff

All frequencies are in cycles per unit length, so the unitary Fourier
transform has no constant factor. The spectral subspace may be empty. -/

def P (U : Set (Euc d)) (ξ : Euc d) :=
  ∫ x in U, Complex.exp ((-2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)

def kinetic (p : Euc d) := (2 * Real.pi * ‖p‖) ^ 2
def inside (E : ℝ) (p : Euc d) := max (E - kinetic p) 0
def outside (E : ℝ) (p : Euc d) := max (kinetic p - E) 0

def kernel (φ : ℕ → Euc d → ℂ) (T : Finset ℕ) (p q : Euc d) :=
  ∑ j ∈ T, conj (φ j p) * φ j q

def diagonal (φ : ℕ → Euc d → ℂ) (T : Finset ℕ) (p : Euc d) :=
  ∑ j ∈ T, ‖φ j p‖ ^ 2

def modes (U : Set (Euc d)) (S : Finset ℕ) (E : ℝ) :=
  S.filter (fun j => dirichletEig0 U j < E)

def wave (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ)
    (E : ℝ) (p ξ : Euc d) := kernel φ (modes U S E) p (p + ξ)

/-- The Fourier data used from the spectral theorem and Plancherel.
The last equality is the pairing of a mode with a plane wave on U. -/
structure Parseval (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ) : Prop where
  meas : ∀ j, Measurable (φ j)
  measP : Measurable (P U)
  massP : (∫ ξ, ‖P U ξ‖ ^ 2) = vol U
  mass : ∀ j ∈ S, (∫ p, ‖φ j p‖ ^ 2) = 1
  energyInt : ∀ j ∈ S, Integrable (fun p => kinetic p * ‖φ j p‖ ^ 2)
  energy : ∀ j ∈ S, (∫ p, kinetic p * ‖φ j p‖ ^ 2) ≤ dirichletEig0 U j
  orth : ∀ T : Finset ℕ, T ⊆ S → ∀ c : ℕ → ℂ,
    (∫ p, ‖∑ j ∈ T, c j * φ j p‖ ^ 2) = ∑ j ∈ T, ‖c j‖ ^ 2
  pairing : ∀ j ∈ S, ∀ p : Euc d, (∫ ξ, conj (P U ξ) * φ j (p + ξ)) = φ j p

variable {S T : Finset ℕ} {φ : ℕ → Euc d → ℂ}

theorem kernelSwap (φ : ℕ → Euc d → ℂ) (T : Finset ℕ) (p q : Euc d) :
    ‖kernel φ T p q‖ = ‖kernel φ T q p‖ := by
  have h : kernel φ T p q = conj (kernel φ T q p) := by
    simp [kernel, map_sum, mul_comm]
  rw [h, RCLike.norm_conj]

theorem Parseval.kernelMass (h : Parseval U S φ) (hT : T ⊆ S) (p : Euc d) :
    (∫ q, ‖kernel φ T p q‖ ^ 2) = diagonal φ T p := by
  simpa [kernel, diagonal] using h.orth T hT (fun j => conj (φ j p))

theorem Parseval.massInt (h : Parseval U S φ) {j : ℕ} (hj : j ∈ S) :
    Integrable (fun p => ‖φ j p‖ ^ 2) :=
  Integrable.of_integral_ne_zero ((h.mass j hj).trans_ne one_ne_zero)

theorem Parseval.kernelInt (h : Parseval U S φ) (hT : T ⊆ S) (p : Euc d) :
    Integrable (fun q => ‖kernel φ T p q‖ ^ 2) := by
  by_cases hz : ∀ j ∈ T, φ j p = 0
  · have he (q : Euc d) : kernel φ T p q = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj]; simp
    simp [he]
  · push Not at hz
    obtain ⟨i, hi, hne⟩ := hz
    apply Integrable.of_integral_ne_zero
    rw [h.kernelMass hT]
    exact (Finset.sum_pos' (fun j _ => sq_nonneg ‖φ j p‖)
      ⟨i, hi, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩).ne'

theorem Parseval.pairInt (h : Parseval U S φ) (hU : IsFiniteVolOpen U) {j : ℕ}
    (hj : j ∈ S) (p : Euc d) :
    Integrable (fun ξ => conj (P U ξ) * φ j (p + ξ)) := by
  have hi := Integrable.of_integral_ne_zero (h.massP.trans_ne hU.vol_pos.ne')
  have hj' := (h.massInt hj).comp_add_left p
  have hp := h.measP
  have hm := h.meas j
  refine (hi.add hj').mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun ξ => ?_
  simp only [Pi.add_apply, norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖P U ξ‖ - ‖φ j (p + ξ)‖), sq_nonneg ‖P U ξ‖, sq_nonneg ‖φ j (p + ξ)‖]

theorem Parseval.pairKernel (h : Parseval U S φ) (hU : IsFiniteVolOpen U)
    (hT : T ⊆ S) (p : Euc d) :
    Integrable (fun ξ => conj (P U ξ) * kernel φ T p (p + ξ)) ∧
    (∫ ξ, conj (P U ξ) * kernel φ T p (p + ξ)) = (diagonal φ T p : ℂ) := by
  have hi (j : ℕ) (hj : j ∈ T) :=
    (h.pairInt hU (hT hj) p).const_mul (conj (φ j p))
  have he (ξ : Euc d) : conj (P U ξ) * kernel φ T p (p+ξ) =
      ∑ j ∈ T, conj (φ j p) * (conj (P U ξ) * φ j (p+ξ)) := by
    rw [kernel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, diagonal, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, h.pairing j (hT hj), Complex.conj_mul', Complex.ofReal_pow]

theorem Parseval.first (h : Parseval U S φ) (hU : IsFiniteVolOpen U)
    (hT : T ⊆ S) (p : Euc d) :
    Integrable (fun ξ => ‖P U ξ - kernel φ T p (p+ξ)‖ ^ 2) ∧
    (∫ ξ, ‖P U ξ - kernel φ T p (p+ξ)‖ ^ 2) = vol U - diagonal φ T p := by
  obtain ⟨hi, he⟩ := h.pairKernel hU hT p
  have hp := Integrable.of_integral_ne_zero (h.massP.trans_ne hU.vol_pos.ne')
  have hk := (h.kernelInt hT p).comp_add_left p
  have hd (ξ : Euc d) : ‖P U ξ - kernel φ T p (p+ξ)‖ ^ 2 =
      ‖P U ξ‖ ^ 2 - 2 * (conj (P U ξ) * kernel φ T p (p+ξ)).re +
        ‖kernel φ T p (p+ξ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  simp only [hd]
  have ht : Integrable (fun ξ => ‖P U ξ‖ ^ 2 - 2 *
      (conj (P U ξ) * kernel φ T p (p+ξ)).re) := hp.sub (hi.re.const_mul _)
  refine ⟨ht.add hk, ?_⟩
  have hir : Integrable (fun ξ => (conj (P U ξ) * kernel φ T p (p+ξ)).re) := hi.re
  have hre : (∫ ξ, (conj (P U ξ) * kernel φ T p (p+ξ)).re) =
      (∫ ξ, conj (P U ξ) * kernel φ T p (p+ξ)).re := integral_re hi
  rw [integral_add ht hk, integral_sub hp (hir.const_mul _), integral_const_mul,
    hre, he, Complex.ofReal_re, h.massP,
    integral_add_left_eq_self (fun q => ‖kernel φ T p q‖ ^ 2) p, h.kernelMass hT]
  ring

theorem Parseval.diagonalInt (h : Parseval U S φ) (hT : T ⊆ S) :
    Integrable (diagonal φ T) ∧ Integrable (fun q => kinetic q * diagonal φ T q) := by
  unfold diagonal
  simp only [Finset.mul_sum]
  exact ⟨integrable_finsetSum _ (fun j hj => h.massInt (hT hj)),
    integrable_finsetSum _ (fun j hj => h.energyInt _ (hT hj))⟩

theorem Parseval.inoutInt (h : Parseval U S φ) (hT : T ⊆ S) {E : ℝ} (hE : 0 < E) :
    Integrable (fun q => inside E q * diagonal φ T q) ∧
    Integrable (fun q => outside E q * diagonal φ T q) := by
  obtain ⟨hi, ho⟩ := h.diagonalInt hT
  have hn (q : Euc d) : 0 ≤ diagonal φ T q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := h.meas
  constructor
  · refine (hi.const_mul E).mono' (Measurable.aestronglyMeasurable (by
      unfold inside kinetic diagonal; fun_prop)) (Eventually.of_forall fun q => ?_)
    unfold inside
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hn q))]
    exact mul_le_mul_of_nonneg_right
      (max_le (sub_le_self _ (sq_nonneg _)) hE.le) (hn q)
  · refine ho.mono' (Measurable.aestronglyMeasurable (by
      unfold outside kinetic diagonal; fun_prop)) (Eventually.of_forall fun q => ?_)
    unfold outside
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hn q))]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ hE.le) (sq_nonneg _)) (hn q)

theorem Parseval.traceDiff (h : Parseval U S φ) {E : ℝ} (hE : 0 < E) :
    (∫ p, inside E p * diagonal φ (modes U S E) p) -
      (∫ p, outside E p * diagonal φ (modes U S E) p) ≥ trace U S E := by
  let T := modes U S E
  have hT : T ⊆ S := Finset.filter_subset _ _
  obtain ⟨hi, ho⟩ := h.inoutInt hT hE
  have he (p : Euc d) :
      inside E p * diagonal φ T p - outside E p * diagonal φ T p =
        ∑ j ∈ T, (E * ‖φ j p‖ ^ 2 - kinetic p * ‖φ j p‖ ^ 2) := by
    rw [← sub_mul, show inside E p - outside E p = E - kinetic p by
      unfold inside outside; grind, diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => sub_mul _ _ _
  rw [← integral_sub hi ho]
  simp_rw [he]
  have hj (j : ℕ) (hm : j ∈ T) : Integrable (fun p => E * ‖φ j p‖ ^ 2 -
      kinetic p * ‖φ j p‖ ^ 2) :=
    ((h.massInt (hT hm)).const_mul E).sub (h.energyInt j (hT hm))
  rw [integral_finsetSum _ hj]
  calc
    _ ≥ ∑ j ∈ T, (E - dirichletEig0 U j) := by
      apply Finset.sum_le_sum
      intro j hm
      rw [integral_sub ((h.massInt (hT hm)).const_mul _) (h.energyInt j (hT hm)),
        integral_const_mul, h.mass _ (hT hm), mul_one]
      exact sub_le_sub_left (h.energy _ (hT hm)) _
    _ = trace U S E := by
      unfold T modes trace
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with ht
      · exact (max_eq_left (sub_nonneg.mpr ht.le)).symm
      · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))).symm

theorem Parseval.second (h : Parseval U S φ) (hT : T ⊆ S) {E : ℝ} (hE : 0 < E) :
    (∀ᵐ p : Euc d, Integrable (fun ξ => outside E (p+ξ) * ‖kernel φ T p (p+ξ)‖ ^ 2)) ∧
    Integrable (fun p => ∫ ξ, outside E (p+ξ) * ‖kernel φ T p (p+ξ)‖ ^ 2) ∧
    (∫ p, ∫ ξ, outside E (p+ξ) * ‖kernel φ T p (p+ξ)‖ ^ 2) =
      ∫ q, outside E q * diagonal φ T q := by
  let g := fun qp : Euc d × Euc d => outside E qp.1 * ‖kernel φ T qp.1 qp.2‖ ^ 2
  have hm := h.meas
  have hrow (q : Euc d) : (∫ p, g (q,p)) = outside E q * diagonal φ T q := by
    dsimp only [g]
    rw [integral_const_mul, h.kernelMass hT]
  have hg : Integrable g (volume.prod volume) := by
    apply jointInt (by unfold g outside kinetic kernel; fun_prop)
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        mul_nonneg (le_max_right _ _) (sq_nonneg _)
    · exact Eventually.of_forall fun q => (h.kernelInt hT q).const_mul (outside E q)
    · simp_rw [hrow]
      exact (h.inoutInt hT hE).2
  have he (p : Euc d) : (∫ ξ, outside E (p+ξ) * ‖kernel φ T p (p+ξ)‖ ^ 2) =
      ∫ q, g (q,p) := by
    rw [← integral_add_left_eq_self (fun q => g (q,p)) p]
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by simp only [g, kernelSwap φ T p (p+ξ)]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hg.prod_left_ae] with p hp
    simp_rw [show ∀ ξ, ‖kernel φ T p (p+ξ)‖ = ‖kernel φ T (p+ξ) p‖ from
      fun ξ => kernelSwap _ _ _ _]
    exact hp.comp_add_left p
  · simp_rw [he]
    exact hg.integral_prod_right
  · simp_rw [he]
    rw [← integral_prod_symm g hg, integral_prod g hg]
    simp_rw [hrow]

def error (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ)
    (E : ℝ) (p ξ : Euc d) :=
  block (inside E p) (outside E (p+ξ)) (P U ξ) (wave U S φ E p ξ)

theorem errorNonneg (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ)
    (E : ℝ) (p ξ : Euc d) : 0 ≤ error U S φ E p ξ :=
  blockPos (le_max_right _ _) (le_max_right _ _) _ _

theorem Parseval.measWave (h : Parseval U S φ) {α : Type*} [MeasurableSpace α]
    {E : α → ℝ} {p ξ : α → Euc d} (hE : Measurable E)
    (hp : Measurable p) (hξ : Measurable ξ) :
    Measurable (fun x => wave U S φ (E x) (p x) (ξ x)) := by
  have hm := h.meas
  simp only [wave, kernel, modes, Finset.sum_filter]
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (measurableSet_lt measurable_const hE) (by fun_prop) measurable_const

theorem Parseval.measError (h : Parseval U S φ) {α : Type*} [MeasurableSpace α]
    {E : α → ℝ} {p ξ : α → Euc d} (hE : Measurable E)
    (hp : Measurable p) (hξ : Measurable ξ) :
    Measurable (fun x => error U S φ (E x) (p x) (ξ x)) := by
  have hm := h.measWave hE hp hξ
  have ht := h.measP
  unfold error block inside outside kinetic
  fun_prop

/-- The two integrals in §2, prior to Cauchy–Schwarz. -/
theorem Parseval.blocks (h : Parseval U S φ) (hU : IsFiniteVolOpen U)
    {E : ℝ} (hE : 0 < E) (hL : (∫ p : Euc d, inside E p) = L d E) :
    (∀ᵐ p : Euc d, Integrable (error U S φ E p)) ∧
    Integrable (fun p => ∫ ξ, error U S φ E p ξ) ∧
    (∫ p, ∫ ξ, error U S φ E p ξ) ≤ L d E * vol U - trace U S E := by
  let T := modes U S E
  have hT : T ⊆ S := Finset.filter_subset _ _
  have hi := Integrable.of_integral_ne_zero (hL.trans_ne (Lpos d hE).ne')
  let A := fun p : Euc d => inside E p * vol U - inside E p * diagonal φ T p
  let D := fun p : Euc d => ∫ ξ, outside E (p+ξ) * ‖kernel φ T p (p+ξ)‖ ^ 2
  obtain ⟨hi2, hd, hd'⟩ := h.second hT hE
  have hi1 := (h.inoutInt hT hE).1
  have ha : Integrable A := (hi.mul_const _).sub hi1
  have he : (fun p => ∫ ξ, error U S φ E p ξ) =ᵐ[volume] (fun p => A p + D p) := by
    filter_upwards [hi2] with p hp
    obtain ⟨hfirst, hrow⟩ := h.first hU hT p
    change (∫ ξ, inside E p * ‖P U ξ - kernel φ T p (p+ξ)‖ ^ 2 +
      outside E (p+ξ) * ‖kernel φ T p (p+ξ)‖ ^ 2) = _
    rw [integral_add (hfirst.const_mul _) hp, integral_const_mul, hrow, mul_sub]
  refine ⟨?_, (ha.add hd).congr he.symm, ?_⟩
  · filter_upwards [hi2] with p hp
    exact (((h.first hU hT p).1).const_mul (inside E p)).add hp
  · rw [integral_congr_ae he, integral_add ha hd, hd']
    unfold A
    rw [integral_sub (hi.mul_const _) hi1, integral_mul_const, hL]
    unfold T
    linarith only [h.traceDiff hE]

end Projection

end Drum
end
