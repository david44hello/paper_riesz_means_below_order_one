-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The scaled beta identity adapts PolyaSums. See THIRD_PARTY.md.
module

public import Drum.Proofs.Variational
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ} {U : Set (Euc d)} {E σ : ℝ}

def layer (σ E t : ℝ) := σ * (E - t) ^ (σ - 1)

theorem layer_int (hσ : 0 < σ) (E : ℝ) :
    IntervalIntegrable (layer σ E) volume 0 E := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ (σ - 1)) volume E 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi := h.comp_sub_left E
  rw [sub_self, sub_zero] at hi
  exact hi.const_mul _

theorem layer_cut (hσ : 0 < σ) (hE : 0 < E) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..E, (Ici x).indicator (layer σ E) t) = (max (E-x) 0) ^ σ := by
  rw [intervalIntegral.integral_of_le hE.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici]
  have heq : Icc 0 E ∩ Ici x = Icc x E := by
    ext a
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.trans h.1, h.2⟩, h.1⟩⟩
  rw [heq]
  rcases le_or_gt x E with h | h
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      max_eq_left (sub_nonneg.mpr h)]
    unfold layer
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (σ - 1)) E,
      sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hσ.ne', sub_zero, mul_div_cancel₀ _ hσ.ne']
  · rw [Icc_eq_empty_of_lt h, setIntegral_empty, max_eq_right (sub_nonpos.mpr h.le),
      Real.zero_rpow hσ.ne']

theorem finite_spectrum (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) :
    {i | dirichletEig0 U i ≤ E}.Finite := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 ((dirichletEig0_tendsto_atTop hd hU).eventually
    (eventually_gt_atTop E)))
  exact (Set.finite_lt_nat N).subset fun i hi => lt_of_not_ge fun hin => (hN i hin).not_ge hi

/-- Layer cake for the closed count. Only finitely many modes can occur. -/
theorem layer_count (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (hE : 0 < E) :
    IntervalIntegrable (fun t => layer σ E t * dirichletCount U t) volume 0 E ∧
    (∫ t in (0:ℝ)..E, layer σ E t * dirichletCount U t) = rieszMean σ U E := by
  have hne : U ≠ ∅ := by
    intro hh
    have h := hU.2.1
    rw [hh, measure_empty] at h
    exact lt_irrefl _ h
  let S := (finite_spectrum hd hU E).toFinset
  let f (j : ℕ) := (Ici (dirichletEig0 U j)).indicator (layer σ E)
  have hi : ∀ j ∈ S, IntervalIntegrable (f j) volume 0 E := by
    intro j _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hE.le]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hE.le).mp
      (layer_int hσ E)).indicator measurableSet_Ici
  have he : Set.EqOn (fun t => layer σ E t * dirichletCount U t)
      (fun t => ∑ j ∈ S, f j t) (Set.uIcc 0 E) := by
    intro t ht
    rw [Set.uIcc_of_le hE.le] at ht
    have hset : {j : ℕ | dirichletEig0 U j ≤ t} =
        ↑(S.filter (fun j => dirichletEig0 U j ≤ t)) := by
      ext j
      simp only [Finset.mem_coe, Finset.mem_filter, S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨h.trans ht.2, h⟩, And.right⟩
    dsimp only
    simp only [dirichletCount, if_neg hne, hset, Set.ncard_coe_finset, f, Set.indicator,
      Set.mem_Ici, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · apply (IntervalIntegrable.sum S hi).congr
    intro x hx
    rw [Finset.sum_apply]
    exact (he (Set.uIoc_subset_uIcc hx)).symm
  · rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum hi,
      rieszMean, if_neg hne, tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun j _ => layer_cut hσ hE (dirichletEig0_nonneg U j)
    · intro j hj
      have hgt : E < dirichletEig0 U j := lt_of_not_ge fun h => hj (Set.Finite.mem_toFinset _ |>.mpr h)
      rw [max_eq_right (sub_nonpos.mpr hgt.le), Real.zero_rpow hσ.ne']

/- The following beta integral is adapted from Dave Goel, Pólya's bound for
sums of Dirichlet eigenvalues, PolyaSums/Proofs/ElemCalculus.lean, Apache-2.0.
It is specialized below to the count-to-Riesz transform. -/
private theorem beta_scaled {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1)) =
      a ^ (s + t - 1) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
  have h := Complex.betaIntegral_scaled (s : ℂ) (t : ℂ) ha
  rw [Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ) (by simpa using hs) (by simpa using ht)] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have e : (∫ x in (0 : ℝ)..a, ((x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - x) ^ ((t : ℂ) - 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le ha.le] at hx
    beta_reduce
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2),
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [e, h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cpow ha.le, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]


theorem layer_weyl (d : ℕ) (V : ℝ) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ t in (0:ℝ)..E, layer σ E t * (weylConst 0 d * V * t ^ ((d:ℝ)/2))) =
      weylConst σ d * E ^ ((d:ℝ)/2+σ) * V := by
  have hn : 0 < 1 + (d:ℝ)/2 := by positivity
  have heq : (∫ t in (0:ℝ)..E, layer σ E t * (weylConst 0 d * V * t ^ ((d:ℝ)/2))) =
      σ * weylConst 0 d * V *
      ∫ t in (0:ℝ)..E, t ^ ((1+(d:ℝ)/2)-1) * (E-t) ^ (σ-1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [layer]
    rw [add_sub_cancel_left]
    ring
  rw [heq, beta_scaled hE hn hσ, show (1+(d:ℝ)/2)+σ-1 = (d:ℝ)/2+σ by ring]
  have hg := Real.Gamma_pos_of_pos hn
  unfold weylConst
  rw [add_zero, Real.Gamma_one, show 1+σ+(d:ℝ)/2 = (1+(d:ℝ)/2)+σ by ring,
    add_comm 1 σ, Real.Gamma_add_one hσ.ne']
  field_simp

theorem layer_gap (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (hE : 0 < E) :
    IntervalIntegrable (fun t => layer σ E t * countGap U t) volume 0 E ∧
    (∫ t in (0:ℝ)..E, layer σ E t * countGap U t) =
      weylConst σ d * E ^ ((d:ℝ)/2+σ) * deficit U σ E := by
  obtain ⟨hi, he⟩ := layer_count hd hU hσ hE
  have hw : IntervalIntegrable
      (fun t => layer σ E t * (weylConst 0 d * vol U * t ^ ((d:ℝ)/2))) volume 0 E :=
    (layer_int hσ E).mul_continuousOn
      (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn
  simp only [countGap, mul_sub]
  refine ⟨hw.sub hi, ?_⟩
  rw [intervalIntegral.integral_sub hw hi, he, layer_weyl d _ hσ hE,
    deficit, riesz, if_neg hσ.ne', mul_sub, mul_div_cancel₀ _ (by
      have := weylConst_pos hσ.le d
      positivity)]

theorem primitive_gap (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    IntervalIntegrable (countGap U) volume 0 E ∧
    (∫ t in (0:ℝ)..E, countGap U t) = weylConst 1 d * E ^ ((d:ℝ)/2+1) * deficit U 1 E := by
  simpa [layer] using layer_gap hd hU zero_lt_one hE

end Drum
end
