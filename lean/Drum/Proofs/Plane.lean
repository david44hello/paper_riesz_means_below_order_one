-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Trial
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Trial

variable {d : ℕ} {U : Set (Euc d)} {w : Euc d → ℝ} {φ : ℕ → Euc d → ℝ}
  {k σ E : ℝ}

theorem wave_nonneg (g w : Euc d → ℝ) (p : Euc d) : 0 ≤ wave g w p := sq_nonneg _

/-- Compression by a bounded trial is a contraction on each normalized mode. -/
theorem wave_contraction (hφ : Expansion U φ) (hw : w ∈ testFunctions U)
    (hw' : ∀ x, |w x| ≤ 1) (j : ℕ) :
    Integrable (wave (φ j) w) ∧ (∫ p, wave (φ j) w p) ≤ 1 := by
  obtain ⟨hj, hu⟩ := hφ.1 j
  have hi : Integrable (fun x => φ j x * w x) :=
    hj.integrable_mul (hw.1.continuous.memLp_of_hasCompactSupport hw.2.1 (p := 2))
  let g (x : Euc d) : ℂ := (φ j x * w x : ℝ)
  have h1 : Integrable g := hi.ofReal
  have hbound (x) : ‖g x‖ ≤ ‖φ j x‖ := by
    simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw' x)
  have h2 : MemLp g 2 := hj.of_le h1.aestronglyMeasurable (ae_of_all _ hbound)
  obtain ⟨hF, eq⟩ := plancherel_core h1 h2
  refine ⟨hF, eq.trans_le ?_⟩
  have hb := (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj
  have he : (∫ x, ‖φ j x‖ ^ 2) = 1 := by simpa [mass, Real.norm_eq_abs] using hu
  exact (integral_mono ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h2)
    hb (fun x => pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)).trans_eq he

/-- Omit the nonpositive terms of the shifted energy form. -/
theorem wave_pointwise (hm : Modulation) (hφ : Expansion U φ) (hw : w ∈ testFunctions U)
    (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hE : E ≤ k^2) (p : Euc d) :
    (E - kinetic p) * mass w - energy w ≤
      ∑ j ∈ Projection.index hd hU k, max (E - dirichletEig0 U j) 0 * wave (φ j) w p := by
  obtain ⟨ha, hb⟩ := hm hφ w hw p
  have hc := (ha.mul_left E).sub hb
  rw [show (E - kinetic p) * mass w - energy w =
    E * mass w - (energy w + kinetic p * mass w) by ring]
  refine hasSum_le ?_ hc (hasSum_sum_of_ne_finset_zero ?_)
  · intro i
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (wave_nonneg _ _ _)
  · intro i hi
    have hlt : k^2 < dirichletEig0 U i :=
      lt_of_not_ge fun h => hi ((finite_spectrum hd hU _).mem_toFinset.mpr h)
    rw [max_eq_right (sub_nonpos.mpr (hE.trans hlt.le)), zero_mul]

/-- Integrated order-one trial inequality at a cutoff no larger than k². -/
theorem wave_integral (seaLaw : SeaIdentities) (hm : Modulation) (hφ : Expansion U φ)
    (hw : w ∈ testFunctions U) (hw' : ∀ x, |w x| ≤ 1)
    (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) (hk : E ≤ k^2) :
    Projection.L d E * mass w - states d E * energy w ≤
      Projection.trace U (Projection.index hd hU k) E := by
  obtain ⟨_, hfin, hv, hi, he⟩ := seaLaw d hd E hE
  let I := Projection.index hd hU k
  let g (i : ℕ) (p : Euc d) := max (E - dirichletEig0 U i) 0 * wave (φ i) w p
  have hg (i : ℕ) (_ : i ∈ I) : IntegrableOn (g i) (sea d E) :=
    ((wave_contraction hφ hw hw' i).1.const_mul _).integrableOn
  have hc : IntegrableOn (fun _ : Euc d => energy w) (sea d E) := integrableOn_const hfin.ne
  calc
    _ = ∫ p in sea d E, (E - kinetic p) * mass w - energy w := by
      rw [integral_sub (hi.mul_const _) hc, integral_mul_const, he, setIntegral_const,
        smul_eq_mul, ← hv]
      rfl
    _ ≤ ∫ p in sea d E, ∑ i ∈ I, g i p := integral_mono
      ((hi.mul_const _).sub hc) (integrable_finsetSum I hg)
      (wave_pointwise hm hφ hw hd hU hk)
    _ ≤ _ := by
      rw [integral_finsetSum I hg]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [g]
      rw [integral_const_mul]
      obtain ⟨hint, hb⟩ := wave_contraction hφ hw hw' i
      exact mul_le_of_le_one_right (le_max_right _ _)
        ((setIntegral_le_integral hint (ae_of_all _ fun _ => wave_nonneg _ _ _)).trans hb)

/-- Integrate before normalizing to include orders strictly between one and two. -/
theorem wave_average (seaLaw : SeaIdentities) (moment : CutFirstMoment)
    (hm : Modulation) (hφ : Expansion U φ) (hw : w ∈ testFunctions U)
    (hw' : ∀ x, |w x| ≤ 1) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hk : 0 < k) (hs : 1 ≤ σ) :
    mass w - 6 * timeScale d σ k * energy w ≤ rieszMean σ U (k^2) / Projection.normal d k σ := by
  obtain ⟨hi, he⟩ := moment d hd k σ hk hs
  rw [← Projection.cutTrace hd hU hk hs]
  have h := (Projection.Lint d hk hs).mul_const (mass w)
  calc
    _ = ∫ x, Projection.L d (k^2*x) * mass w - states d (k^2*x) * energy w
        ∂Projection.cut d k σ := by
      rw [integral_sub h (hi.mul_const _), integral_mul_const, integral_mul_const,
        Projection.cutMass d hk hs, he, one_mul]
    _ ≤ _ := by
      refine integral_mono_ae (h.sub (hi.mul_const _)) (Projection.traceInt _ _ _ hs) ?_
      filter_upwards [Projection.cutSupport d k σ] with x hx
      exact wave_integral seaLaw hm hφ hw hw' hd hU (mul_pos (sq_pos_of_pos hk) hx.1)
        (mul_le_of_le_one_right (sq_nonneg _) hx.2)

end Trial

theorem clippedRayleigh_proof (spec : Trial.DirichletExpansion)
    (hm : Trial.Modulation) (ha : Trial.ClipApproximation)
    (seaLaw : Trial.SeaIdentities) (moment : Trial.CutFirstMoment) : ClippedRayleigh := by
  intro d hd U hU k σ hk hs v hv z hz
  obtain ⟨φ, hφ⟩ := spec hd hU
  obtain ⟨w, hw, hlim⟩ := ha hU v hv z hz
  have ht := timeScale_pos hd (zero_le_one.trans hs) hk
  rw [riesz, if_neg (zero_lt_one.trans_le hs).ne', show (d:ℝ) + 2 * σ = 2 * ((d:ℝ)/2 + σ) by ring,
    Real.rpow_mul hk.le, Real.rpow_two, mul_assoc (6 * timeScale d σ k)]
  apply le_of_tendsto (hlim.sub_const _)
  exact Eventually.of_forall fun n =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (hw n).2.2 (by positivity : 0 ≤ 6 * timeScale d σ k))
      (mass (w n))).trans (Trial.wave_average seaLaw moment hm hφ (hw n).1 (hw n).2.1 hd hU hk hs)

end Drum
end
