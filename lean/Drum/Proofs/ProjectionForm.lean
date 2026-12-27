-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionAverage

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Keeping the test in the real Dirichlet form domain

Identify H¹ with a real subspace of complex L² on frequency space via
the multiplier (1 + kinetic)^(1/2). We test closed-subspace membership
against the orthogonal complement. This uses only scalar Fubini. -/

abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (Euc d))
def W (ξ : Euc d) := Real.sqrt (1 + kinetic ξ)

def encodes (m : H d) (f : Euc d → ℂ) : Prop :=
  ∀ᵐ ξ, m ξ = W ξ • f ξ

def belongs (M : Submodule ℝ (H d)) (f : Euc d → ℂ) : Prop :=
  ∃ m ∈ M, encodes m f

/-- Real and imaginary modulations of individual eigenfunctions.
In physical space the paired factor is 2 Re(c exp(-2πi p·x)). -/
structure Modulations (S : Finset ℕ) (φ : ℕ → Euc d → ℂ) (M : Submodule ℝ (H d)) : Prop where
  reality : ∀ j ∈ S, ∀ p, φ j (-p) = conj (φ j p)
  stable : ∀ j ∈ S, ∀ (c : ℂ) (p : Euc d),
    belongs M (fun ξ => c * φ j (p + ξ) + conj c * φ j (-p + ξ))

variable {S T : Finset ℕ} {φ : ℕ → Euc d → ℂ} {M : Submodule ℝ (H d)}

theorem Wsq (ξ : Euc d) : W ξ ^ 2 = 1 + kinetic ξ :=
  Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

theorem Wnorm (ξ : Euc d) (u : ℂ) : ‖W ξ • u‖ ^ 2 = (1 + kinetic ξ) * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Wsq]

theorem sqTri {α : Type*} [NormedAddCommGroup α] (v w : α) :
    ‖v‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 + ‖w-v‖ ^ 2) := by
  have h : ‖v‖ ≤ ‖w‖ + ‖w-v‖ := by simpa using norm_sub_le w (w-v)
  nlinarith only [sq_nonneg (‖w‖ - ‖w-v‖), pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem kinBound (p ξ : Euc d) :
    kinetic ξ ≤ 2 * (kinetic p + kinetic (p+ξ)) := by
  have h := sqTri (-ξ) p
  rw [norm_neg, sub_neg_eq_add] at h
  unfold kinetic
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (2*Real.pi))]

/-- An integrated form-norm bound directly from the two error terms. -/
theorem weightedBound {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (k : ℝ) (p ξ : Euc d) (z v : ℂ) :
    let a := inside (k^2*x) p
    let b := outside (k^2*x) (p+ξ)
    a * ‖W ξ • v‖ ^ 2 ≤
      (2+10*k^2) * (a * ‖z‖ ^ 2 + block a b z v) := by
  intro a b
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have he := mul_le_of_le_one_right (sq_nonneg k) hx.2
  have hv : 0 ≤ a * ‖z‖ ^ 2 + block a b z v :=
    add_nonneg (mul_nonneg ha (sq_nonneg _)) (blockPos ha hb _ _)
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg (by positivity) (by simpa only [← h] using hv)
  have hp : kinetic p ≤ k^2 :=
    (sub_nonneg.mp (le_of_lt ((lt_max_iff.mp h).resolve_right (lt_irrefl _)))).trans he
  have hq : kinetic (p+ξ) ≤ b + k^2 := by
    have : kinetic (p+ξ) - k^2*x ≤ b := le_max_left _ _
    linarith
  have hak : a ≤ k^2 :=
    max_le ((sub_le_self _ (show 0 ≤ kinetic p from sq_nonneg _)).trans he) (sq_nonneg _)
  have hξ : 1 + kinetic ξ ≤ 1 + 4*k^2 + 2*b := by linarith [kinBound p ξ]
  have hb' : b * ‖v‖ ^ 2 ≤ a * ‖z‖ ^ 2 + block a b z v := by
    unfold block
    linarith only [mul_nonneg ha (sq_nonneg ‖z‖), mul_nonneg ha (sq_nonneg ‖z - v‖)]
  have hv' : a * ‖v‖ ^ 2 ≤ 2 * (a * ‖z‖ ^ 2 + block a b z v) := by
    unfold block
    linarith only [mul_le_mul_of_nonneg_left (sqTri v z) ha, mul_nonneg hb (sq_nonneg ‖v‖)]
  rw [Wnorm]
  linarith only [mul_le_mul_of_nonneg_right hξ (mul_nonneg ha (sq_nonneg ‖v‖)),
    mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 1+4*k^2),
    mul_le_mul_of_nonneg_right hak (mul_nonneg hb (sq_nonneg ‖v‖)),
    mul_le_mul_of_nonneg_left hb' (sq_nonneg k)]

theorem weightedMeanInt (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hs : 1 ≤ σ)
    (h : BallLaw d) (hp : Parseval U (index hd hU k) φ) :
    let u := mean U (index hd hU k) φ k σ
    MemLp (fun ξ => W ξ • u ξ) 2 := by
  intro u
  have hz : Integrable (radialCost U u (chordCost d σ k)) := (averagedEstimate hd hU hk hs h hp).1
  have hm : Measurable u := hp.measMean k hs
  apply (memLp_two_iff_integrable_sq_norm
    (Measurable.aestronglyMeasurable (by unfold W kinetic; fun_prop))).mpr
  have hpi := Integrable.of_integral_ne_zero (hp.massP.trans_ne hU.vol_pos.ne')
  have hσ : 0 ≤ σ := by linarith
  have ht := timeScale_pos hd hσ hk
  refine ((hpi.const_mul 2).add (hz.const_mul
    (2 + (timeScale d σ k)⁻¹))).mono'
      (Measurable.aestronglyMeasurable (by unfold W kinetic; fun_prop)) ?_
  refine Eventually.of_forall fun ξ => ?_
  have ha : 1 ≤ (d:ℝ)+2*σ-2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : timeScale d σ k * kinetic ξ ≤ chordCost d σ k (2*Real.pi*‖ξ‖) := by
    have h2 := (sharpMultiplier_proof _ ha).1 (2*Real.pi*‖ξ‖/k) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    unfold kinetic timeScale
    field_simp
    ring
  have hc := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u ξ‖)
  have hl : kinetic ξ * ‖u ξ‖ ^ 2 ≤ (timeScale d σ k)⁻¹ *
      radialCost U u (chordCost d σ k) ξ := by
    rw [← div_eq_inv_mul, le_div_iff₀ ht]
    unfold radialCost
    linarith only [hc, show 0 ≤ fourierResidual U u ξ from sq_nonneg _]
  have hr : ‖P U ξ - u ξ‖ ^ 2 ≤ radialCost U u (chordCost d σ k) ξ :=
    le_add_of_nonneg_right (mul_nonneg (chordPos hd hs hk (by positivity)) (sq_nonneg _))
  rw [Real.norm_of_nonneg (sq_nonneg _), Wnorm]
  simp only [Pi.add_apply]
  linarith only [sqTri (u ξ) (P U ξ), hl, hr]

def pairing (ψ : H d) (U : Set (Euc d)) (S : Finset ℕ)
    (φ : ℕ → Euc d → ℂ) (k : ℝ) (t : Point d × Euc d) :=
  A k t.1 * ⟪ψ t.2, W t.2 • V U S φ k t.1 t.2⟫

theorem squareInt (ψ : H d) : Integrable (fun ξ => ‖ψ ξ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp ψ).aestronglyMeasurable).mp (Lp.memLp ψ)

theorem pairInt (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hs : 1 ≤ σ)
    (h : BallLaw d) (hp : Parseval U (index hd hU k) φ) (ψ : H d) :
    Integrable (pairing ψ U (index hd hU k) φ k) ((law d k σ).prod volume) := by
  let S := index hd hU k
  have hpi := Integrable.of_integral_ne_zero (hp.massP.trans_ne hU.vol_pos.ne')
  have hA := (massLaw h hk hs).1
  have hJ := (blocksLaw hd hU hk hs h hp).1
  have hm : Measurable (pairing ψ U S φ k) := by
    have hv : Measurable (fun t : Point d × Euc d => V U S φ k t.1 t.2) :=
      hp.measWave (by fun_prop) (by fun_prop) (by fun_prop)
    have hψ := (Lp.stronglyMeasurable ψ).measurable
    unfold pairing A inside W kinetic
    fun_prop
  refine ((hA.mul_prod (squareInt ψ)).add
    (((hA.mul_prod hpi).add hJ).const_mul (2+10*k^2))).mono' hm.aestronglyMeasurable ?_
  have hx : ∀ᵐ z ∂law d k σ, z.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (cutSupport d k σ)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Euc d)))).ae hx]
    with t ht
  let v := V U S φ k t.1 t.2
  let w := W t.2 • v
  have ha : 0 ≤ A k t.1 := le_max_right _ _
  have he : A k t.1 * ‖w‖ ^ 2 ≤ (2+10*k^2) *
      (A k t.1 * ‖P U t.2‖ ^ 2 + J U S φ k t) :=
    weightedBound ht k t.1.2 t.2 (P U t.2) v
  change ‖A k t.1 * ⟪ψ t.2, w⟫‖ ≤ A k t.1 * ‖ψ t.2‖ ^ 2 +
    (2 + 10*k^2) * (A k t.1 * ‖P U t.2‖ ^ 2 + J U S φ k t)
  rw [norm_mul, Real.norm_of_nonneg ha]
  have hle : ‖⟪ψ t.2, w⟫‖ ≤ ‖ψ t.2‖ ^ 2 + ‖w‖ ^ 2 := by
    refine le_trans (norm_inner_le_norm _ _) ?_
    nlinarith [sq_nonneg (‖ψ t.2‖ - ‖w‖)]
  linarith only [he, mul_le_mul_of_nonneg_left hle ha]

theorem belongs_zero (M : Submodule ℝ (H d)) :
    belongs M (fun _ => 0) := by
  refine ⟨0, M.zero_mem, ?_⟩
  simp [encodes]

theorem belongs_add {f g : Euc d → ℂ} (hf : belongs M f) (hg : belongs M g) :
    belongs M (fun ξ => f ξ + g ξ) := by
  obtain ⟨x, hx, hfx⟩ := hf
  obtain ⟨y, hy, hgy⟩ := hg
  refine ⟨x+y, M.add_mem hx hy, ?_⟩
  filter_upwards [Lp.coeFn_add x y, hfx, hgy] with ξ hξ h1 h2
  simp only [hξ, Pi.add_apply, h1, h2, smul_add]

theorem belongs_sum {F : ℕ → Euc d → ℂ} (h : ∀ j ∈ T, belongs M (F j)) :
    belongs M (fun ξ => ∑ j ∈ T, F j ξ) := by
  induction T using Finset.induction_on with
  | empty => simpa using belongs_zero M
  | @insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    exact belongs_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Modulations.pair (hm : Modulations S φ M) (hT : T ⊆ S) (p : Euc d) :
    belongs M (fun ξ => kernel φ T p (p+ξ) + kernel φ T (-p) (-p+ξ)) := by
  unfold kernel
  simp only [← Finset.sum_add_distrib]
  apply belongs_sum (F := fun j ξ =>
    conj (φ j p) * φ j (p+ξ) + conj (φ j (-p)) * φ j (-p+ξ))
  intro j hj
  rw [hm.reality j (hT hj)]
  exact hm.stable j (hT hj) (conj (φ j p)) p

/-- Opposite momenta recover the real test. No measurability of a choice
    of approximating sequences is used. -/
theorem pairedZero (hm : Modulations S φ M) {ψ : H d} (hψ : ψ ∈ Mᗮ)
    (U : Set (Euc d)) (k x : ℝ) (p : Euc d) :
    (∫ ξ, pairing ψ U S φ k ((x,p),ξ) + pairing ψ U S φ k ((x,-p),ξ)) = 0 := by
  have hT : modes U S (k^2*x) ⊆ S := Finset.filter_subset _ _
  obtain ⟨m, hmem, he⟩ := hm.pair hT p
  have hz := (Submodule.mem_orthogonal M ψ).mp hψ m hmem
  rw [real_inner_comm, L2.inner_def] at hz
  have ha : A k (x,-p) = A k (x,p) := by simp [A, inside, kinetic]
  calc
    _ = ∫ ξ, A k (x,p) * ⟪ψ ξ, m ξ⟫ := by
      apply integral_congr_ae
      filter_upwards [he] with ξ hξ
      dsimp only [pairing, V, wave]
      rw [hξ, smul_add, inner_add_right, mul_add, ha]
    _ = 0 := by rw [integral_const_mul, hz, mul_zero]

theorem pairingZero (hm : Modulations S φ M) {ψ : H d} (hψ : ψ ∈ Mᗮ)
    (hi : Integrable (pairing ψ U S φ k) ((law d k σ).prod volume)) (hs : 1 ≤ σ) :
    (∫ t, pairing ψ U S φ k t ∂(law d k σ).prod volume) = 0 := by
  let _ := cutFinite d k hs
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
  have hi' := Measure.ae_ae_of_ae_prod hi.prod_right_ae
  apply integral_eq_zero_of_ae
  filter_upwards [hi', hi.integral_prod_left.prod_right_ae] with x hx hg
  let F := fun p ξ => pairing ψ U S φ k ((x,p), ξ)
  let G := fun p => ∫ ξ, F p ξ
  change (∫ p, G p) = 0
  have hG : Integrable G := hg
  have hneg : ∀ᵐ p, Integrable (F (-p)) :=
    (Measure.measurePreserving_neg (volume : Measure (Euc d))).quasiMeasurePreserving.ae hx
  have hz : (∫ p, G p + G (-p)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx, hneg] with p hp hn
    change (∫ ξ, F p ξ) + (∫ ξ, F (-p) ξ) = 0
    rw [← integral_add hp hn]
    exact pairedZero hm hψ U k x p
  rw [integral_add hG hG.comp_neg, integral_neg_eq_self G] at hz
  linarith

theorem meanBelongs (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hs : 1 ≤ σ)
    (h : BallLaw d) (hp : Parseval U (index hd hU k) φ)
    (hm : Modulations (index hd hU k) φ M) :
    belongs M.topologicalClosure (mean U (index hd hU k) φ k σ) := by
  let _ := cutFinite d k hs
  let S := index hd hU k
  let u := mean U S φ k σ
  have hu : MemLp (fun ξ => W ξ • u ξ) 2 := weightedMeanInt hd hU hk hs h hp
  let m := hu.toLp _
  have he : encodes m u := hu.coeFn_toLp
  refine ⟨m, ?_, he⟩
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro ψ hψ
  have hi := pairInt hd hU hk hs h hp ψ
  have hz := pairingZero hm hψ hi hs
  rw [L2.inner_def, ← hz, integral_prod_symm _ hi]
  apply integral_congr_ae
  have hia := (massLaw h hk hs).1
  have hJ := (blocksLaw hd hU hk hs h hp).1
  filter_upwards [he, hJ.prod_left_ae] with ξ hξ hξ'
  have ha : ∀ z : Point d, 0 ≤ A k z := fun _ => le_max_right _ _
  have hb : ∀ z : Point d, 0 ≤ C k ξ z := fun _ => le_max_right _ _
  have hv : Measurable (fun z => V U S φ k z ξ) :=
    hp.measWave (by fun_prop) (by fun_prop) measurable_const
  have ham : Measurable (fun z : Point d => A k z) := by unfold A inside kinetic; fun_prop
  have hv' := waveInt (μ := law d k σ) (P := P U ξ) (v := fun z => V U S φ k z ξ)
    ha hb hia (ham.smul hv).aestronglyMeasurable hξ'
  rw [hξ, real_inner_smul_right]
  change W ξ * ⟪ψ ξ, ∫ z, A k z • V U S φ k z ξ ∂law d k σ⟫ = _
  rw [← integral_inner hv', ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only [pairing]
  rw [real_inner_smul_right, real_inner_smul_right, mul_left_comm]

end Projection

end Drum
end
