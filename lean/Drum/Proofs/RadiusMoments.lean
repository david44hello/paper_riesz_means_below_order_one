-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingReflection

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! The domination in (K:surf:path) requires polynomial moments of the
range radius. Only the one-dimensional reflection laws are needed. -/

/-- Absolute moments of a scaled square root of a gamma variable. -/
theorem maxLaw_moment {a : ℝ} (ha : 0 < a) (c : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => ‖y‖ ^ k) (maxLaw a c) := by
  let f (u : ℝ) := Real.exp (-u) * u^(a-1) / Real.Gamma a
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measurable (fun u : ℝ => c * Real.sqrt u) := by fun_prop
  have hp : Measurable (fun y : ℝ => ‖y‖ ^ k) := by fun_prop
  rw [maxLaw, integrable_map_measure hp.aestronglyMeasurable hm.aemeasurable]
  apply (integrable_withDensity_iff_integrable_smul hf.real_toNNReal).mpr
  have he : -1 < a - 1 + 1/2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hi := (kernel_moment he zero_lt_one).1
  refine (hi.const_mul (‖c‖^k / Real.Gamma a)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h : 0 < u := hu
  have h0 : 0 ≤ f u := by unfold f; positivity
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ h0, Function.comp_apply,
    norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg u), mul_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast h.le, kernel, neg_one_mul, Real.rpow_add h]
  unfold f
  ring

theorem projection_moment {q : Heat} (hq : q ≠ .resolvent) (t : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => ‖y‖ ^ k) (projectionMeasure q t) := by
  cases q with
  | resolvent => exact (hq rfl).elim
  | content => exact maxLaw_moment (by norm_num : (0:ℝ) < 1/2) _ _
  | trace => exact maxLaw_moment zero_lt_one _ _

/-- Passing to the closure of the countable path does not enlarge its
supremum norm when the range is compact. -/
theorem radius_as_sup {p : Path d} (h : FullRange (points p none)) :
    (⨆ j : ℕ, ‖p j‖) = radius (points p none) := by
  have hle (j : ℕ) : ‖p j‖ ≤ radius (points p none) :=
    (radius_bound h.1).2 _ (sample_mem p none j)
  have hb : BddAbove (Set.range (fun j => ‖p j‖)) := by
    refine ⟨radius (points p none), ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hle j
  have hs : points p none ⊆ {z | ‖z‖ ≤ ⨆ j : ℕ, ‖p j‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
    rintro _ ⟨j, rfl⟩
    exact le_ciSup hb j
  refine le_antisymm (ciSup_le hle) (csSup_le (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨z, hz, rfl⟩)
  · exact (norm_nonneg _).trans (le_ciSup hb 0)
  · exact hs hz

/-- Widths in the two signed coordinate directions bound the norm of
each point of the range, hence also its radius. -/
theorem radius_le_coord_widths {Z : Set (Euc d)} (hz : IsCompact Z) :
    radius Z ≤ ∑ i : Fin d, (width Z (EuclideanSpace.single i 1) +
      width Z (-EuclideanSpace.single i 1)) := by
  let e (i : Fin d) : Euc d := EuclideanSpace.single i 1
  have hb (n : Euc d) : BddAbove (insert 0 ((fun z => -⟪z,n⟫) '' Z)) :=
    ((hz.image (show Continuous (fun z : Euc d => -⟪z,n⟫) by fun_prop)).insert 0).bddAbove
  have h0 (n : Euc d) : 0 ≤ width Z n := le_csSup (hb n) (Set.mem_insert _ _)
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨z, hZ, rfl⟩)
  · exact Finset.sum_nonneg fun i _ => add_nonneg (h0 _) (h0 _)
  have hproj (n : Euc d) : -⟪z,n⟫ ≤ width Z n :=
    le_csSup (hb n) (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hZ))
  have decomp : (∑ i, z i • e i) = z := by
    simpa only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  calc
    ‖z‖ = ‖∑ i, z i • e i‖ := congrArg norm decomp.symm
    _ ≤ ∑ i, ‖z i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (width Z (e i) + width Z (-e i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he : ⟪z, e i⟫ = z i := by simp [e, EuclideanSpace.inner_single_right]
      have lo := hproj (e i)
      have hi := hproj (-e i)
      rw [he] at lo
      rw [inner_neg_right, neg_neg, he] at hi
      rw [norm_smul, show ‖e i‖ = 1 by simp [e], mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [lo, h0 (-e i)], hi.trans (le_add_of_nonneg_left (h0 _))⟩

variable {q : Heat} {t : ℝ} {μ : Measure (Path d)}

theorem radius_aestronglyMeasurable (paths : ∀ᵐ p ∂μ, FullRange (points p none)) :
    AEStronglyMeasurable (fun p => radius (points p none)) μ := by
  have hm : Measurable (fun p : Path d => ⨆ j : ℕ, ‖p j‖) :=
    Measurable.iSup fun j => (measurable_pi_apply j).norm
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [paths] with p hp using radius_as_sup hp

/-- Every positive integral moment follows by pulling the scalar law
back to each coordinate and summing the finitely many bounds in Lᵏ. -/
theorem radius_memLp (hq : q ≠ .resolvent)
    (paths : ∀ᵐ p ∂μ, FullRange (points p none) ∧ p 0 = 0)
    (reflection : ∀ n : Euc d, ‖n‖ = 1 →
      Measure.map (fun p => width (points p none) n) μ = projectionMeasure q t)
    {k : ℕ} (hk : k ≠ 0) :
    MemLp (fun p => radius (points p none)) (k : ℝ≥0∞) μ := by
  have hlaw : MemLp (fun y : ℝ => y) (k : ℝ≥0∞) (projectionMeasure q t) := by
    apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
      (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)).mp
    simpa only [id_eq, ENNReal.toReal_natCast, Real.rpow_natCast] using projection_moment hq t k
  have hw (n : Euc d) (hn : ‖n‖ = 1) :
      MemLp (fun p => width (points p none) n) (k : ℝ≥0∞) μ := by
    have hm : AEMeasurable (fun p => width (points p none) n) μ := by
      have hmeas : Measurable (fun p => sampleWidth none p n) :=
        (sample_width_meas none).comp (measurable_id.prodMk measurable_const)
      refine hmeas.aemeasurable.congr ?_
      filter_upwards [paths] with p hp using width_as_sup hp.1 hp.2 none n
    rw [← reflection n hn] at hlaw
    exact hlaw.comp_of_map hm
  let e (i : Fin d) : Euc d := EuclideanSpace.single i 1
  have hs : MemLp (fun p => ∑ i : Fin d, (width (points p none) (e i) +
      width (points p none) (-e i))) (k : ℝ≥0∞) μ :=
    memLp_finsetSum Finset.univ fun i _ =>
      (hw (e i) (by simp [e])).add (hw (-e i) (by simp [e]))
  refine hs.mono' (radius_aestronglyMeasurable (paths.mono fun _ hp => hp.1)) ?_
  filter_upwards [paths] with p hp
  rw [Real.norm_of_nonneg (radius_bound hp.1.1).1]
  exact radius_le_coord_widths hp.1.1

/-- The path moment needed to integrate the deterministic sweep estimate.
We retain positive time in the heat law interface, although the marginal
moment bound holds for every scale. -/
theorem radius_moments {d : ℕ} {q : Heat} {t : ℝ} {μ : Measure (Path d)}
    [IsProbabilityMeasure μ] (hd : 2 ≤ d) (hq : q ≠ .resolvent) (_ht : 0 < t)
    (paths : ∀ᵐ p ∂μ, FullRange (points p none) ∧ p 0 = 0)
    (reflection : ∀ n : Euc d, ‖n‖ = 1 →
      Measure.map (fun p => width (points p none) n) μ = projectionMeasure q t) :
    Integrable (fun p => (1 + radius (points p none))^d + radius (points p none)) μ := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : 1 ≤ (d : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ d by omega)
  have hr := radius_memLp hq paths reflection hd0
  have hshift : MemLp (fun p => 1 + radius (points p none)) (d : ℝ≥0∞) μ :=
    (memLp_const (1 : ℝ)).add hr
  refine ((hshift.integrable_norm_pow hd0).add (hr.integrable hd1)).congr ?_
  filter_upwards [paths] with p hp
  simp only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg zero_le_one (radius_bound hp.1.1).1)]

end Moving
end Drum
end
