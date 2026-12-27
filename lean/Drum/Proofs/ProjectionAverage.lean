-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionBlocks

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## One average over cutoff and momentum -/

/-- The two scalar momentum integrals. -/
structure BallLaw (d : ℕ) : Prop where
  mass : ∀ E : ℝ, 0 < E → (∫ p : Euc d, inside E p) = L d E
  shift : ∀ E : ℝ, 0 < E → ∀ ξ : Euc d,
    (∫ p, transfer (inside E p) (outside E (p+ξ))) =
      L d E * multiplier d (2 * Real.pi * ‖ξ‖ / Real.sqrt E)

abbrev Point (d : ℕ) := ℝ × Euc d
abbrev law (d : ℕ) (k σ : ℝ) : Measure (Point d) := (cut d k σ).prod volume

def A (k : ℝ) (z : Point d) := inside (k^2*z.1) z.2
def C (k : ℝ) (ξ : Euc d) (z : Point d) := outside (k^2*z.1) (z.2+ξ)
def V (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ)
    (k : ℝ) (z : Point d) (ξ : Euc d) := wave U S φ (k^2*z.1) z.2 ξ
def J (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ)
    (k : ℝ) (t : Point d × Euc d) := error U S φ (k^2*t.1.1) t.1.2 t.2

def mean (U : Set (Euc d)) (S : Finset ℕ) (φ : ℕ → Euc d → ℂ)
    (k σ : ℝ) (ξ : Euc d) := ∫ z, A k z • V U S φ k z ξ ∂law d k σ

variable {S : Finset ℕ} {φ : ℕ → Euc d → ℂ}

theorem massLaw (h : BallLaw d) (hk : 0 < k) (hs : 1 ≤ σ) :
    Integrable (A k) (law d k σ) ∧ (∫ z, A k z ∂law d k σ) = 1 := by
  let _ := cutFinite d k hs
  have hi : (fun x => ∫ p : Euc d, A k (x,p)) =ᵐ[cut d k σ] fun x => L d (k^2*x) := by
    filter_upwards [cutSupport d k σ] with x hx
    exact h.mass _ (mul_pos (sq_pos_of_pos hk) hx.1)
  have ht : Integrable (A k) (law d k σ) := by
    apply jointInt (by unfold A inside kinetic; fun_prop)
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_max_right _ _
    · filter_upwards [cutSupport d k σ, hi] with x hx he
      exact Integrable.of_integral_ne_zero (he.trans_ne (Lpos d (mul_pos (sq_pos_of_pos hk) hx.1)).ne')
    · exact (Lint d hk hs).congr hi.symm
  exact ⟨ht, (integral_prod _ ht).trans ((integral_congr_ae hi).trans (cutMass d hk hs))⟩

theorem transferLaw (h : BallLaw d) (hd : 1 ≤ d) (hk : 0 < k) (hs : 1 ≤ σ)
    (ξ : Euc d) :
    Integrable (fun z => transfer (A k z) (C k ξ z)) (law d k σ) ∧
    (∫ z, transfer (A k z) (C k ξ z) ∂law d k σ) =
      multiplier ((d:ℝ)+2*σ-2) (2*Real.pi*‖ξ‖/k) := by
  let _ := cutFinite d k hs
  have ht : Integrable (fun z => transfer (A k z) (C k ξ z)) (law d k σ) := by
    refine (massLaw h hk hs).1.mono' (Measurable.aestronglyMeasurable (by
      unfold transfer A C inside outside kinetic; fun_prop)) (Eventually.of_forall ?_)
    intro z
    have h1 := transferBounds (show 0 ≤ A k z from le_max_right _ _)
      (show 0 ≤ C k ξ z from le_max_right _ _)
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2
  refine ⟨ht, (integral_prod _ ht).trans (Eq.trans ?_ (cutMultiplier hd hk hs (2*Real.pi*‖ξ‖)))⟩
  apply integral_congr_ae
  filter_upwards [cutSupport d k σ] with x hx
  simpa only [A, C, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le] using
    h.shift (k^2*x) (mul_pos (sq_pos_of_pos hk) hx.1) ξ

theorem blocksLaw (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hs : 1 ≤ σ)
    (h : BallLaw d) (hp : Parseval U (index hd hU k) φ) :
    Integrable (J U (index hd hU k) φ k) ((law d k σ).prod volume) ∧
    (∫ z, J U (index hd hU k) φ k z ∂(law d k σ).prod volume) ≤ freq U σ k := by
  let _ := cutFinite d k hs
  let S := index hd hU k
  let f := fun t : ℝ × (Euc d × Euc d) => error U S φ (k^2*t.1) t.2.1 t.2.2
  let g := fun x : ℝ => L d (k^2*x) * vol U - trace U S (k^2*x)
  have hm : Measurable f := hp.measError (by fun_prop) (by fun_prop) (by fun_prop)
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      Integrable (fun u => f (x,u)) (volume.prod volume) ∧
      (∫ p, ∫ ξ, f (x,p,ξ)) ≤ g x := by
    have hE := mul_pos (sq_pos_of_pos hk) hx.1
    obtain ⟨hi, hr, hx'⟩ := hp.blocks hU hE (h.mass _ hE)
    have hj : Measurable (fun u => f (x,u)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    refine ⟨jointInt hj ?_ hi hr, hx'⟩
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => errorNonneg _ _ _ _ _ _
  have hgi : Integrable g (cut d k σ) :=
    ((Lint d hk hs).mul_const _).sub (traceInt U S k hs)
  have hi : Integrable f ((cut d k σ).prod (volume.prod volume)) := by
    apply jointInt hm
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => errorNonneg _ _ _ _ _ _
    · filter_upwards [cutSupport d k σ] with x hx
      exact (he x hx).1
    · refine hgi.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [cutSupport d k σ] with x hx
      have hn : 0 ≤ ∫ u, f (x,u) ∂volume.prod volume :=
        integral_nonneg fun _ => errorNonneg _ _ _ _ _ _
      rw [Real.norm_of_nonneg hn, integral_prod _ (he x hx).1]
      exact (he x hx).2
  have hj : Integrable (J U S φ k) ((law d k σ).prod volume) :=
    ((measurePreserving_prodAssoc _ _ _).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨hj, ?_⟩
  rw [integral_prod _ hj, integral_prod _ hj.integral_prod_left, ← cutGap hd hU hk hs]
  apply integral_mono_ae hj.integral_prod_left.integral_prod_left hgi
  filter_upwards [cutSupport d k σ] with x hx
  exact (he x hx).2

theorem Parseval.measMean (hp : Parseval U S φ) (k : ℝ) (hs : 1 ≤ σ) :
    Measurable (mean U S φ k σ) := by
  let _ := cutFinite d k hs
  have hm : Measurable (fun t : Euc d × Point d => A k t.2 • V U S φ k t.2 t.1) := by
    have ha : Measurable (fun t : Euc d × Point d => A k t.2) := by unfold A inside kinetic; fun_prop
    have hv : Measurable (fun t : Euc d × Point d => V U S φ k t.2 t.1) :=
      hp.measWave (by fun_prop) (by fun_prop) (by fun_prop)
    exact ha.smul hv
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := law d k σ)).measurable

theorem measMultiplier (a : ℝ) : Measurable (multiplier a) := by
  unfold multiplier
  by_cases ha : a = 1
  · subst a
    simp only [ite_true]
    exact measurable_const.sub (MultiplierProof.measurableChord.comp (by fun_prop))
  · have h : Measurable (fun t : ℝ × ℝ => chord (t.1 ^ 2 / (4 * t.2)) * betaWeight a t.2) := by
      apply Measurable.mul (MultiplierProof.measurableChord.comp (by fun_prop))
      unfold betaWeight
      fun_prop
    simp only [ite_eq_right ha, intervalEq zero_le_one]
    exact measurable_const.sub
      ((h.stronglyMeasurable.integral_prod_right' (ν := unitμ)).measurable.div measurable_const)

theorem chordPos (hd : 1 ≤ d) (hs : 1 ≤ σ) (hk : 0 < k) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ chordCost d σ k p := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ (d:ℝ) + 2*σ-2 := by linarith
  have : 0 ≤ (d:ℝ) + 2*σ-2+2 := by linarith
  exact le_trans (by positivity) ((sharpMultiplier_proof _ h1).1 _ (div_nonneg hp hk.le))

theorem averagedEstimate (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hk : 0 < k) (hs : 1 ≤ σ)
    (h : BallLaw d) (hp : Parseval U (index hd hU k) φ) :
    let u := mean U (index hd hU k) φ k σ
    Integrable (radialCost U u (chordCost d σ k)) ∧
    (∫ ξ, radialCost U u (chordCost d σ k) ξ) ≤ freq U σ k := by
  intro u
  let _ := cutFinite d k hs
  let S := index hd hU k
  let R := radialCost U u (chordCost d σ k)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ (d:ℝ) + 2*σ-2 := by linarith
  have hmeas : Measurable R := by
    have hu : Measurable u := hp.measMean k hs
    have hP := hp.measP
    have hm := measMultiplier ((d:ℝ)+2*σ-2)
    change Measurable (fun ξ => ‖P U ξ - u ξ‖ ^ 2 +
      ((multiplier ((d:ℝ)+2*σ-2) (2*Real.pi*‖ξ‖/k))⁻¹-1) * ‖u ξ‖ ^ 2)
    fun_prop
  obtain ⟨hi, he⟩ := blocksLaw hd hU hk hs h hp
  obtain ⟨hia, hma⟩ := massLaw h hk hs
  have hl : R ≤ᵐ[volume] (fun ξ => ∫ z, J U S φ k (z,ξ) ∂law d k σ) := by
    filter_upwards [hi.prod_left_ae] with ξ hξ
    obtain ⟨hit, hmt⟩ := transferLaw h hd hk hs ξ
    have ht := (MultiplierProof.multiplierBounds h1 (2*Real.pi*‖ξ‖/k)).1
    have ha : ∀ z : Point d, 0 ≤ A k z := fun _ => le_max_right _ _
    have hb : ∀ z : Point d, 0 ≤ C k ξ z := fun _ => le_max_right _ _
    have hv : Measurable (fun z => V U S φ k z ξ) :=
      hp.measWave (by fun_prop) (by fun_prop) measurable_const
    have hm : Measurable (fun z : Point d => A k z) := by unfold A inside kinetic; fun_prop
    have hv' := waveInt (μ := law d k σ) (P := P U ξ) (v := fun z => V U S φ k z ξ)
      ha hb hia (hm.smul hv).aestronglyMeasurable hξ
    exact averageSquare (P := P U ξ) (v := fun z => V U S φ k z ξ) ha hb hia hma hv' hit hξ ht hmt
  have hn (ξ : Euc d) : 0 ≤ R ξ :=
    add_nonneg (sq_nonneg _) (mul_nonneg (chordPos hd hs hk (by positivity)) (sq_nonneg _))
  have hr : Integrable R := by
    refine hi.integral_prod_right.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hl] with ξ hξ
    rw [Real.norm_of_nonneg (hn ξ)]
    exact hξ
  refine ⟨hr, (integral_mono_ae hr hi.integral_prod_right hl).trans ?_⟩
  exact (integral_prod_symm _ hi).symm.trans_le he

end Projection

end Drum
end
