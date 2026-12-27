-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Integrate bounded positive multipliers against an atomic spectral measure.
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

public section

open MeasureTheory Set

namespace HeatDomain

/-- A summable family of nonnegative weights defines a finite spectral
measure supported on the nonnegative half-line. -/
theorem exists_spectralMeasure
    {eig W : ℕ → ℝ} {M : ℝ}
    (heig : ∀ k, 0 ≤ eig k)
    (hW : ∀ k, 0 ≤ W k)
    (hs : HasSum W M) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ ∧
      μ univ = ENNReal.ofReal M ∧
      μ (Iio 0) = 0 ∧
      ∀ f : ℝ → ℝ, Measurable f →
        (∀ z, 0 ≤ z → 0 ≤ f z ∧ f z ≤ 1) →
        (∫ z, f z ∂μ) = ∑' k, W k * f (eig k) := by
  let ν : ℕ → Measure ℝ :=
    fun k ↦ ENNReal.ofReal (W k) • Measure.dirac (eig k)

  have hmass : Measure.sum ν univ = ENNReal.ofReal M := by
    rw [Measure.sum_apply _ MeasurableSet.univ,
      ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg hW hs.summable]
    refine tsum_congr fun k ↦ ?_
    dsimp only [ν]
    rw [_root_.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ (eig k)),
      smul_eq_mul, mul_one]

  have hneg : Measure.sum ν (Iio 0) = 0 := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine tsum_eq_zero_iff.2 fun k ↦ ?_
    have hk : eig k ∉ Iio (0 : ℝ) := (heig k).not_gt
    dsimp only [ν]
    rw [_root_.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem hk, smul_zero]

  let : IsFiniteMeasure (Measure.sum ν) :=
    ⟨hmass.le.trans_lt ENNReal.ofReal_lt_top⟩

  refine ⟨Measure.sum ν, inferInstance, hmass, hneg, ?_⟩
  intro f hf hb

  have hae : ∀ᵐ z ∂(Measure.sum ν), 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using hneg

  have hint : Integrable f (Measure.sum ν) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_of_nonneg (hb z hz).1]
    exact (hb z hz).2

  rw [← (MeasureTheory.hasSum_integral_measure hint).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [ν]
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (hW k), smul_eq_mul]

end HeatDomain
