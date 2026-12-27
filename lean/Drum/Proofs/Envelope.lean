-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Threshold
public import Drum.Proofs.MovingCost

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier

variable {d : ℕ} {x : Euc d} {I : Finset ℕ} {v : ℕ → Euc d → ℝ} {f g : Euc d → ℝ}

def sqSum (I : Finset ℕ) (v : ℕ → Euc d → ℝ) (x : Euc d) := ∑ i ∈ I, (v i x) ^ 2

private theorem pd_sq (h : DifferentiableAt ℝ f x) (l : Fin d) :
    pd l (fun y => (f y)^2) x = 2 * f x * pd l f x := by
  unfold pd
  change (fderiv ℝ (f ^ 2) x) _ = _
  rw [fderiv_pow 2 h]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rfl

private theorem pd_sqSum (hv : ∀ i ∈ I, DifferentiableAt ℝ (v i) x) (l : Fin d) :
    pd l (sqSum I v) x = 2 * ∑ i ∈ I, v i x * pd l (v i) x := by
  rw [Finset.mul_sum]
  have hh : pd l (sqSum I v) x = ∑ i ∈ I, pd l (fun y => v i y ^ 2) x := by
    unfold pd sqSum
    rw [fderiv_fun_sum (fun i hi => show DifferentiableAt ℝ
      (fun y => (v i y)^2) x from (hv i hi).pow 2)]
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1))
      (fun i => fderiv ℝ (fun y => v i y ^ 2) x) I
  rw [hh]
  exact Finset.sum_congr rfl fun i hi => by rw [pd_sq (hv i hi), mul_assoc]

private theorem component_bound (x : Euc d) (l : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hv : ∀ i ∈ I, DifferentiableAt ℝ (v i) x)
    (hn : ∀ y, 0 ≤ f y)
    (he : ∀ y, (f y)^2 = sqSum I v y + (g y)^2) :
    pd l f x ^ 2 ≤ (∑ i ∈ I, pd l (v i) x ^ 2) + pd l g x ^ 2 := by
  by_cases hz : f x = 0
  · have hmin : IsLocalMin f x := Eventually.of_forall fun y => hz.trans_le (hn y)
    unfold pd
    rw [hmin.fderiv_eq_zero]
    change (0:ℝ)^2 ≤ _
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have he' : (fun y => (f y)^2) = (fun y => sqSum I v y + (g y)^2) := funext he
  have hd' : DifferentiableAt ℝ (sqSum I v) x :=
    DifferentiableAt.fun_sum (fun i hi => (hv i hi).pow 2)
  have hc : f x * pd l f x =
      (∑ i ∈ I, v i x * pd l (v i) x) + g x * pd l g x := by
    have ht := pd_sq hf l
    rw [he'] at ht
    have he'' : pd l (fun y => sqSum I v y + (g y)^2) x =
        pd l (sqSum I v) x + pd l (fun y => (g y)^2) x := by
      unfold pd
      rw [fderiv_fun_add hd' (show DifferentiableAt ℝ (fun y => g y^2) x from hg.pow 2)]
      rfl
    rw [he'', pd_sqSum hv, pd_sq hg] at ht
    linarith
  have hdiag : 0 ≤ ∑ i ∈ I,
      (pd l f x * v i x - f x * pd l (v i) x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoly :
      0 ≤ pd l f x ^ 2 * sqSum I v x -
          2 * pd l f x * f x * (∑ i ∈ I, v i x * pd l (v i) x) +
          f x ^ 2 * ∑ i ∈ I, pd l (v i) x ^ 2 := by
    unfold sqSum
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine hdiag.trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
  have hsq := sq_nonneg (pd l f x * g x - f x * pd l g x)
  nlinarith only [hpoly, hsq, congrArg (fun a => a * pd l f x ^ 2) (he x),
    congrArg (fun a => 2 * pd l f x * f x * a) hc]

theorem gradient_envelope (hf : f ∈ testFunctions Set.univ) (hg : g ∈ testFunctions Set.univ)
    (hv : ∀ i ∈ I, v i ∈ testFunctions Set.univ)
    (hn : ∀ y, 0 ≤ f y)
    (he : ∀ y, (f y)^2 = sqSum I v y + (g y)^2) (x : Euc d) :
    gradSq f x ≤ (∑ i ∈ I, gradSq (v i) x) + gradSq g x := by
  unfold gradSq
  rw [Finset.sum_comm (s := I), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => component_bound x l (hf.1.differentiable (by simp) x)
    (hg.1.differentiable (by simp) x) (fun i hi => (hv i hi).1.differentiable (by simp) x) hn he

theorem form_envelope (hf : f ∈ testFunctions Set.univ) (hg : g ∈ testFunctions Set.univ)
    (hv : ∀ i ∈ I, v i ∈ testFunctions Set.univ)
    (hn : ∀ y, 0 ≤ f y)
    (he : ∀ y, (f y)^2 = sqSum I v y + (g y)^2) :
    mass f + energy f ≤ (∑ i ∈ I, (mass (v i) + energy (v i))) + (mass g + energy g) := by
  have hm (i) (hi : i ∈ I) := Moving.sq_integrable (hv i hi)
  have hd' (i) (hi : i ∈ I) := Moving.grad_integrable (hv i hi)
  have he' : mass f = (∑ i ∈ I, mass (v i)) + mass g := by
    unfold mass
    simp_rw [he, sqSum]
    rw [integral_add (integrable_finsetSum I hm) (Moving.sq_integrable hg),
      integral_finsetSum I hm]
  have he'' : energy f ≤ (∑ i ∈ I, energy (v i)) + energy g := by
    unfold energy
    rw [← integral_finsetSum I hd', ← integral_add (integrable_finsetSum I hd')
      (Moving.grad_integrable hg)]
    exact integral_mono (Moving.grad_integrable hf)
      ((integrable_finsetSum I hd').add (Moving.grad_integrable hg)) (gradient_envelope hf hg hv hn he)
  rw [Finset.sum_add_distrib]
  linarith

/-- Smooth enlargement of the vector norm, strictly larger on an arbitrary
compact set. The positive regularizer uses an independent cutoff. -/
theorem exists_envelope {K : Set (Euc d)} (hK : IsCompact K)
    (hv : ∀ i ∈ I, v i ∈ testFunctions Set.univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ testFunctions (Set.univ : Set (Euc d)),
      (∀ x ∈ K, 0 ≤ f x ∧ sqSum I v x < (f x)^2) ∧
      mass f + energy f ≤ (∑ i ∈ I, (mass (v i) + energy (v i))) + ε := by
  have hk : IsCompact (K ∪ ⋃ i ∈ I, tsupport (v i)) :=
    hK.union (I.isCompact_biUnion fun i hi => (hv i hi).2.1)
  obtain ⟨R, hr, hR⟩ := hk.isBounded.subset_ball_lt 0 (0 : Euc d)
  let b : ContDiffBump (0 : Euc d) := ⟨R, R+1, hr, by linarith⟩
  have hb : (⇑b) ∈ testFunctions Set.univ :=
    ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have h1 (x) (hx : x ∈ K ∪ ⋃ i ∈ I, tsupport (v i)) : b x = 1 :=
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hR hx))
  have hlim : Tendsto (fun t : ℝ => t^2 * (mass b + energy b)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 2).mul_const (mass b + energy b)
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htε⟩ := (hevent.and (hlim.eventually (gt_mem_nhds hε))).exists
  let g := t • (⇑b)
  have hg : g ∈ testFunctions Set.univ := (testFunctions _).smul_mem t hb
  have hgc : mass g + energy g ≤ ε := by
    have he : mass g = t^2 * mass b := by
      unfold mass
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => mul_pow t (b x) 2)
    rw [he, show energy g = _ from energy_mul hb t, ← mul_add]
    exact htε.le
  have hn (x) : 0 ≤ sqSum I v x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let f (x : Euc d) := b x * Real.sqrt (sqSum I v x + t ^ 2)
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (sqSum I v) := by
    apply ContDiff.sum
    intro i hi
    exact (hv i hi).1.pow 2
  have hf : f ∈ testFunctions Set.univ := by
    refine ⟨b.contDiff.mul ((hs.add contDiff_const).sqrt ?_), b.hasCompactSupport.mul_right, subset_univ _⟩
    intro x
    exact (add_pos_of_nonneg_of_pos (hn x) (sq_pos_of_pos ht)).ne'
  have hnn (x) : 0 ≤ f x := mul_nonneg b.nonneg (Real.sqrt_nonneg _)
  have he (x) : (f x)^2 = sqSum I v x + (g x)^2 := by
    unfold f g
    rw [mul_pow, Real.sq_sqrt (add_nonneg (hn x) (sq_nonneg _)), Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ K ∪ ⋃ i ∈ I, tsupport (v i)
    · rw [h1 x hx]; ring
    · have hz : sqSum I v x = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hx' : v i x = 0 := by
          by_contra hn'
          exact hx (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi,
            subset_tsupport _ (Function.mem_support.mpr hn')⟩))
        rw [hx']; norm_num
      rw [hz]; ring
  refine ⟨f, hf, ?_, (form_envelope hf hg hv hnn he).trans (add_le_add le_rfl hgc)⟩
  intro x hx
  refine ⟨hnn x, ?_⟩
  rw [he]
  have hgt : g x = t := by simp [g, h1 x (Or.inl hx)]
  rw [hgt]
  exact lt_add_of_pos_right _ (sq_pos_of_pos ht)

end Barrier

end Drum
end
