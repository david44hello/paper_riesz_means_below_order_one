-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Crossing
public import Drum.Proofs.AnglesLabelling

@[expose] public section
open Set Filter Topology
open scoped Matrix
noncomputable section
namespace Drum.Phase
open Classical Real

set_option autoImplicit false

/-- Continuous eigenvalues along a unitary path, with multiplicities witnessed
by pointwise independent eigenvectors. Proved below in `unitaryPathLabelling`. -/
def UnitaryPathLabelling : Prop :=
  ∀ {m : ℕ} {x y : ℝ}, x < y → ∀ A : ℝ → CMat m,
    ContinuousOn A (Icc x y) → (∀ s ∈ Icc x y, (A s).conjTranspose * A s = 1) →
    ∃ c : Fin m → ℝ → ℂ, (∀ i, ContinuousOn (c i) (Icc x y)) ∧
      ∀ s ∈ Icc x y, ∃ w : Fin m → CVec m, LinearIndependent ℂ w ∧
        ∀ i, A s *ᵥ w i = c i s • w i

/-- Lift a circle-valued function at a prescribed base point, including points
on the boundary of a convex set. -/
private theorem lift_on_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) {f : E → ℂ}
    (hc : ContinuousOn f S) (hn : ∀ y ∈ S, ‖f y‖ = 1)
    (u : ℝ) (hu : Complex.exp ((u : ℂ) * Complex.I) = f x) :
    ∃ g : E → ℝ, ContinuousOn g S ∧ g x = u ∧
      ∀ y ∈ S, Complex.exp ((g y : ℂ) * Complex.I) = f y := by
  let : ContractibleSpace S := hS.contractibleSpace ⟨x, hx⟩
  let : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace E
  let F : C(S, Circle) :=
    ⟨fun y => ⟨f y, mem_sphere_zero_iff_norm.mpr (hn y y.2)⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hc) _⟩
  obtain ⟨G, ⟨hG, hFG⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F ⟨x, hx⟩ u (Circle.ext hu)
  let g := fun y => if hy : y ∈ S then G ⟨y, hy⟩ else 0
  refine ⟨g, ?_, by simpa [g, hx] using hG, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : S.domRestrict g = G := funext fun y => dite_eq_left y.2
    rw [he]
    exact G.continuous
  · intro y hy
    dsimp [g]
    rw [dite_eq_left hy]
    exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hFG ⟨y,hy⟩)

/-- Uniqueness compares real-valued lifts without discarding the winding number. -/
private theorem lift_eq {x y : ℝ} {f g : ℝ → ℝ} (h : x ≤ y)
    (hf : ContinuousOn f (Icc x y)) (hg : ContinuousOn g (Icc x y))
    (h0 : f x = g x) (he : ∀ t ∈ Icc x y,
      Complex.exp ((f t : ℂ) * Complex.I) = Complex.exp ((g t : ℂ) * Complex.I)) :
    EqOn f g (Icc x y) :=
  Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hf hg
    (fun _ ht => Circle.ext (he _ ht)) (left_mem_Icc.mpr h) h0

variable {m : ℕ}

private theorem norm_one_of_star_mul {z : ℂ} (hz : star z * z = 1) : ‖z‖ = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
    exact hz
  nlinarith [norm_nonneg z]

private theorem unitary_det_norm {A : CMat m} (hu : Aᴴ * A = 1) : ‖A.det‖ = 1 := by
  apply norm_one_of_star_mul
  simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] using
    congrArg Matrix.det hu

open scoped ComplexOrder in
private theorem unitary_eigen_norm {A : CMat m} (hu : Aᴴ * A = 1)
    {v : CVec m} (hv : v ≠ 0) {c : ℂ} (he : A *ᵥ v = c • v) : ‖c‖ = 1 := by
  apply norm_one_of_star_mul
  apply mul_right_cancel₀ (show star v ⬝ᵥ v ≠ 0 from mt dotProduct_star_self_eq_zero.mp hv)
  calc
    star c * c * (star v ⬝ᵥ v) = star (c • v) ⬝ᵥ (c • v) := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    _ = 1 * (star v ⬝ᵥ v) := by
      rw [← he, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu,
        Matrix.one_mulVec, one_mul]

private theorem det_of_eigenbasis {A : CMat m} {w : Fin m → CVec m}
    (hw : LinearIndependent ℂ w) {c : Fin m → ℂ} (he : ∀ i, A *ᵥ w i = c i • w i) :
    A.det = ∏ i, c i := by
  rw [Matrix.det_eq_prod_roots_charpoly, roots_of_eigenbasis hw he, Finset.prod_map_val]

/-- The principal argument on the closed upper semicircle remains continuous
through the starting point -1. -/
private theorem branch_start {l a : ℝ} (hl : l < a) {c : ℝ → ℂ} {θ : ℝ → ℝ}
    (hc : ContinuousOn c (Icc l a)) (hn : ∀ s ∈ Icc l a, ‖c s‖ = 1)
    (h0 : c l = -1) (hp : ∀ s ∈ Ioc l a, 0 < (c s).im)
    (hθ : ContinuousOn θ (Icc l a)) (ht : θ l = π)
    (he : ∀ s ∈ Icc l a, Complex.exp ((θ s : ℂ) * Complex.I) = c s) :
    θ a ∈ Ioo 0 π := by
  have him (s) (hs : s ∈ Icc l a) : 0 ≤ (c s).im := by
    rcases hs.1.eq_or_lt with rfl | h
    · simp [h0]
    · exact (hp s ⟨h, hs.2⟩).le
  have harg : ContinuousOn (fun s => (c s).arg) (Icc l a) := by
    refine (Complex.continuous_re.comp_continuousOn hc).arccos.congr ?_
    intro s hs
    have hne : c s ≠ 0 := norm_ne_zero_iff.mp (by rw [hn s hs]; exact one_ne_zero)
    simpa [hn s hs] using Complex.arg_of_im_nonneg_of_ne_zero (him s hs) hne
  have hmatch : EqOn θ (fun s => (c s).arg) (Icc l a) := by
    refine lift_eq hl.le hθ harg (by simp [ht, h0]) ?_
    intro s hs
    rw [he s hs]
    simpa [hn s hs] using (Complex.norm_mul_exp_arg_mul_I (c s)).symm
  rw [hmatch (right_mem_Icc.mpr hl.le)]
  have ha := hp a (right_mem_Ioc.mpr hl)
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr ha.le) fun h =>
    ha.ne' (Complex.arg_eq_zero_iff.mp h.symm).2, Complex.arg_lt_pi_iff.mpr (.inr ha.ne')⟩

/-- Label a path starting at -1. On its initial part the lift agrees with the
principal argument, and the sum of the lifts gives a lift of the determinant. -/
private theorem label_angles (lab : UnitaryPathLabelling) {l a : ℝ}
    (hl : l < a) (ha : a < 0) (A : ℝ → CMat m)
    (h0 : A l = -1) (hc : ContinuousOn A (Icc l 0))
    (hu : ∀ s ∈ Icc l 0, (A s)ᴴ * A s = 1)
    (hp : ∀ s ∈ Ioc l a, ∀ w : CVec m, w ≠ 0 → ∀ c : ℂ,
      A s *ᵥ w = c • w → 0 < c.im) :
    ∃ θ : Fin m → ℝ → ℝ,
      (∀ i, ContinuousOn (θ i) (Icc l 0)) ∧ (∀ i, θ i a ∈ Ioo 0 π) ∧
      (∀ s ∈ Icc l 0, ∃ w : Fin m → CVec m, LinearIndependent ℂ w ∧ ∀ i,
        A s *ᵥ w i = Complex.exp ((θ i s : ℂ) * Complex.I) • w i) ∧
      (∑ i, θ i l) = (m : ℝ) * π ∧
      ∀ s ∈ Icc l 0, Complex.exp (((∑ i, θ i s : ℝ) : ℂ) * Complex.I) = (A s).det := by
  have hl0 := hl.trans ha
  have hlm := left_mem_Icc.mpr hl0.le
  obtain ⟨c, hcc, hw⟩ := lab hl0 A hc hu
  have hn (i) (s) (hs : s ∈ Icc l 0) : ‖c i s‖ = 1 := by
    obtain ⟨w, hi, he⟩ := hw s hs
    exact unitary_eigen_norm (hu s hs) (hi.ne_zero i) (he i)
  have hcl (i) : c i l = -1 := by
    obtain ⟨w, hi, he⟩ := hw l hlm
    apply smul_left_injective ℂ (hi.ne_zero i)
    change c i l • w i = (-1 : ℂ) • w i
    rw [← he, h0, Matrix.neg_mulVec, Matrix.one_mulVec, neg_smul, one_smul]
  choose θ hθ hθl he using fun i => lift_on_convex (convex_Icc l 0) hlm
    (hcc i) (hn i) π (by rw [Complex.exp_pi_mul_I, hcl i])
  have hsub : Icc l a ⊆ Icc l 0 := Icc_subset_Icc_right ha.le
  refine ⟨θ, hθ, ?_, ?_, ?_, ?_⟩
  · intro i
    refine branch_start hl ((hcc i).mono hsub) (fun s hs => hn i s (hsub hs)) (hcl i)
      ?_ ((hθ i).mono hsub) (hθl i) (fun s hs => he i s (hsub hs))
    intro s hs
    obtain ⟨w, hi, hwc⟩ := hw s (hsub ⟨hs.1.le, hs.2⟩)
    exact hp s hs (w i) (hi.ne_zero i) _ (hwc i)
  · intro s hs
    obtain ⟨w, hi, hwc⟩ := hw s hs
    exact ⟨w, hi, fun i => by rw [he i s hs, hwc i]⟩
  · simp [hθl]
  · intro s hs
    obtain ⟨w, hi, hwc⟩ := hw s hs
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      det_of_eigenbasis hi (c := fun i => c i s) hwc]
    exact Finset.prod_congr rfl fun i _ => he i s hs

/-- Section 8. Follow one labelling up the left edge and then across the
terminal edge. The determinant lifts over the entire rectangle, so the edge
sum agrees exactly with its value at the opposite corner. -/
theorem angular_lift (lab : UnitaryPathLabelling) {m : ℕ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (W : ℝ → ℝ → CMat m)
    (h0 : ∀ z ∈ Icc a 0, W z 0 = -1)
    (hc : ContinuousOn (Function.uncurry W) (Icc a 0 ×ˢ Icc 0 b))
    (hu : ∀ z ∈ Icc a 0, ∀ t ∈ Icc 0 b, (W z t).conjTranspose * W z t = 1)
    (hp : ∀ t ∈ Ioc 0 b, ∀ w : CVec m, w ≠ 0 → ∀ c : ℂ,
      W a t *ᵥ w = c • w → 0 < c.im) :
    ∃ (θ : Fin m → ℝ → ℝ) (φ : ℝ → ℝ),
      (∀ i, ContinuousOn (θ i) (Icc a 0)) ∧ (∀ i, θ i a ∈ Ioo 0 π) ∧
      (∀ z ∈ Icc a 0, ∃ w : Fin m → CVec m, LinearIndependent ℂ w ∧ ∀ i,
        W z b *ᵥ w i = Complex.exp ((θ i z : ℂ) * Complex.I) • w i) ∧
      ContinuousOn φ (Icc 0 b) ∧ φ 0 = (m : ℝ) * π / 2 ∧ φ b = (∑ i, θ i 0) / 2 ∧
      ∀ t ∈ Icc 0 b, Complex.exp ((2 * φ t : ℝ) * Complex.I) = (W 0 t).det := by
  let S := Icc a 0 ×ˢ Icc 0 b
  let l := a - b
  have hl : l < a := sub_lt_self a hb
  have hl0 := hl.trans ha
  have ha' := left_mem_Icc.mpr ha.le
  have h0a := right_mem_Icc.mpr ha.le
  have h0b := left_mem_Icc.mpr hb.le
  have hb' := right_mem_Icc.mpr hb.le
  let p (s : ℝ) := (max a s, min b (s - l))
  have hpl : p l = (a, 0) := by simp [p, max_eq_left hl.le, min_eq_right hb.le]
  have hpt (z) (hz : z ∈ Icc a 0) : p z = (z, b) := by
    have h : b ≤ z - l := by dsimp [l]; linarith [hz.1]
    simp [p, max_eq_right hz.1, min_eq_left h]
  have hpm : MapsTo p (Icc l 0) S := by
    intro s hs
    exact ⟨⟨le_max_left _ _, max_le ha.le hs.2⟩,
      ⟨le_min hb.le (sub_nonneg.mpr hs.1), min_le_left _ _⟩⟩
  have hpc : ContinuousOn p (Icc l 0) := by unfold p; fun_prop
  let A := Function.uncurry W ∘ p
  have hA0 : A l = -1 := by simpa only [A, Function.comp_apply, Function.uncurry, hpl] using h0 a ha'
  have hA : ∀ s ∈ Icc l 0, (A s)ᴴ * A s = 1 :=
    fun s hs => hu _ (hpm hs).1 _ (hpm hs).2
  have hleft : ∀ s ∈ Ioc l a, ∀ w : CVec m, w ≠ 0 → ∀ c : ℂ,
      A s *ᵥ w = c • w → 0 < c.im := by
    intro s hs
    have h : s - l ≤ b := by dsimp [l]; linarith [hs.2]
    have hps : p s = (a, s - l) := by simp [p, max_eq_left hs.2, min_eq_right h]
    simpa only [A, Function.comp_apply, Function.uncurry, hps] using hp (s - l) ⟨sub_pos.mpr hs.1, h⟩
  obtain ⟨θ, hθ, hθa, hw, hθl, he⟩ := label_angles lab hl ha A hA0 (hc.comp hpc hpm) hA hleft
  let D (q : ℝ × ℝ) := (W q.1 q.2).det
  have hDc : ContinuousOn D S :=
    (continuous_id.matrix_det.comp_continuousOn hc)
  have hDn : ∀ q ∈ S, ‖D q‖ = 1 :=
    fun _ hq => unitary_det_norm (hu _ hq.1 _ hq.2)
  have hDl : Complex.exp ((((m : ℝ) * π : ℝ) : ℂ) * Complex.I) = D (a, 0) := by
    have h := he l (left_mem_Icc.mpr hl0.le)
    rw [hθl] at h
    simpa only [A, Function.comp_apply, Function.uncurry, hpl, D] using h
  obtain ⟨G, hG, hGl, hGe⟩ := lift_on_convex ((convex_Icc a 0).prod (convex_Icc 0 b))
    (show (a, (0 : ℝ)) ∈ S from ⟨ha', h0b⟩) hDc hDn _ hDl
  have hbot : EqOn (fun z => G (z, 0)) (fun _ => (m : ℝ) * π) (Icc a 0) := by
    refine lift_eq ha.le (hG.comp (f := fun z => (z, 0)) (by fun_prop)
      (fun z hz => ⟨hz, h0b⟩)) continuousOn_const hGl ?_
    intro z hz
    rw [hGe _ ⟨hz, h0b⟩, hDl]
    simp only [D, h0 z hz, h0 a ha']
  have hedge : EqOn (G ∘ p) (fun s => ∑ i, θ i s) (Icc l 0) := by
    refine lift_eq hl0.le (hG.comp hpc hpm)
      (continuousOn_finsetSum _ fun i _ => hθ i) ?_ ?_
    · simp only [Function.comp_apply, hpl, hGl, hθl]
    · intro s hs
      rw [Function.comp_apply, hGe _ (hpm hs), he s hs]
      rfl
  have hend : G (0, b) = ∑ i, θ i 0 := by
    simpa only [Function.comp_apply, hpt 0 h0a] using hedge (right_mem_Icc.mpr hl0.le)
  have hsub : Icc a 0 ⊆ Icc l 0 := Icc_subset_Icc_left hl.le
  refine ⟨θ, fun t => G (0, t) / 2, fun i => (hθ i).mono hsub, hθa, ?_, ?_,
    congrArg (fun x : ℝ => x / 2) (hbot h0a), congrArg (fun x : ℝ => x / 2) hend, ?_⟩
  · intro z hz
    simpa only [A, Function.comp_apply, Function.uncurry, hpt z hz] using hw z (hsub hz)
  · exact (hG.comp (f := fun t => (0, t)) (by fun_prop)
      (fun t ht => ⟨h0a, ht⟩)).div_const _
  · intro t ht
    rw [show 2 * (G (0, t) / 2) = G (0, t) by ring]
    exact hGe _ ⟨h0a, ht⟩

/-- The path labelling hypothesis in `angular_lift` follows from spectral
cuts and the ordered Hermitian spectrum, with no regularity assumptions on
the eigenvectors. -/
theorem unitaryPathLabelling : UnitaryPathLabelling := by
  intro m x y h A hc hu
  exact hasEigenlabels_unitary h.le A hc hu

/-- Angular part of the Neumann flow, with the path labelling discharged. -/
theorem angular_lift_unconditional {m : ℕ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (W : ℝ → ℝ → CMat m)
    (h0 : ∀ z ∈ Icc a 0, W z 0 = -1)
    (hc : ContinuousOn (Function.uncurry W) (Icc a 0 ×ˢ Icc 0 b))
    (hu : ∀ z ∈ Icc a 0, ∀ t ∈ Icc 0 b, (W z t).conjTranspose * W z t = 1)
    (hp : ∀ t ∈ Ioc 0 b, ∀ w : CVec m, w ≠ 0 → ∀ c : ℂ,
      W a t *ᵥ w = c • w → 0 < c.im) :
    ∃ (θ : Fin m → ℝ → ℝ) (φ : ℝ → ℝ),
      (∀ i, ContinuousOn (θ i) (Icc a 0)) ∧ (∀ i, θ i a ∈ Ioo 0 π) ∧
      (∀ z ∈ Icc a 0, ∃ w : Fin m → CVec m, LinearIndependent ℂ w ∧ ∀ i,
        W z b *ᵥ w i = Complex.exp ((θ i z : ℂ) * Complex.I) • w i) ∧
      ContinuousOn φ (Icc 0 b) ∧ φ 0 = (m : ℝ) * π / 2 ∧ φ b = (∑ i, θ i 0) / 2 ∧
      ∀ t ∈ Icc 0 b, Complex.exp ((2 * φ t : ℝ) * Complex.I) = (W 0 t).det :=
  angular_lift unitaryPathLabelling ha hb W h0 hc hu hp

end Drum.Phase
end
