-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsAssembly
public import Drum.Proofs.RecordsTails

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

theorem primitive_H (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    (∫ t in (0:ℝ)..E, countGap U t) = H U E := by
  rw [(primitive_gap (by omega : 1 ≤ d) hU hE).2,H_def U hE,freq_def U _ hE]
  rfl

/-- Since β=(ν+1)/8, the primitive gain controls one eighth of the
classical increment on *every* final subinterval. -/
theorem eighth (d : ℕ) {r : ℝ} (hr : 0 < r) :
    1 - r ^ (nu d+1) ≤ 8 * (1 - r ^ beta d) := by
  have he : r ^ (nu d+1) = (r ^ beta d)^8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    unfold beta
    norm_num
  rw [he]
  let z := r ^ beta d
  change 1-z^8 ≤ 8*(1-z)
  linarith [sq_nonneg (z-1),sq_nonneg (z^2-1),sq_nonneg (z^4-1)]

theorem primitive_record (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (hr : AtRecord U E) (ht : t ∈ Icc 0 E) :
    (∫ u in (0:ℝ)..E, freq U 1 (Real.sqrt E) / (8*vol U) * index U u) -
      (∫ u in (0:ℝ)..t, freq U 1 (Real.sqrt E) / (8*vol U) * index U u) ≤
    (∫ u in (0:ℝ)..E, countGap U u) - (∫ u in (0:ℝ)..t, countGap U u) := by
  have hp := H_pos heat hd hU hE
  have hv := hU.vol_pos
  have heq : freq U 1 (Real.sqrt E) / (8*vol U) * (factor d 1 E * vol U) = H U E/8 := by
    rw [H_def U hE]; field_simp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_idx U hE,
    primitive_H hd hU hE, heq]
  rcases ht.1.eq_or_lt with hz|hpos
  · subst t; simp only [intervalIntegral.integral_same,mul_zero,sub_zero]; linarith
  rw [integral_idx U hpos, primitive_H hd hU hpos, fac_ratio _ hpos hE,
    mul_assoc _ (factor d 1 E) _, mul_left_comm _ ((t/E) ^ (nu d+1)) _, heq]
  have h := mul_le_mul_of_nonneg_right (eighth d (div_pos hpos hE)) hp.le
  linarith [record_power heat hd hU hE hr hpos ht.2]

/-- Compare with a fixed multiple of the Weyl count. The eighth-power
inequality controls every tail of the primitive, so the increasing weight
`layer σ E` preserves the bound without an endpoint integration by parts. -/
theorem fractional (heat : HeatComparison) : RecordFractional := by
  intro d hd U hU E hE hr σ hs hs'
  let c := freq U 1 (Real.sqrt E) / (8*vol U)
  have hi : IntervalIntegrable (index U) volume 0 E := (idx_cont U).intervalIntegrable _ _
  have hw := layer_idx U hs E
  have hc := (primitive_gap (by omega : 1 ≤ d) hU hE).1
  obtain ⟨hwc,he⟩ := layer_gap (by omega : 1 ≤ d) hU hs hE
  have hwi : IntervalIntegrable (fun t => layer σ E t * (c * index U t)) volume 0 E := by
    simp_rw [mul_left_comm _ c _]
    exact hw.const_mul c
  have h := layer_compare hE hs hs' (hi.const_mul c) hc hwi hwc
    (fun _ ht => primitive_record heat hd hU hE hr ht)
  have hw' : (∫ t in (0:ℝ)..E, layer σ E t * index U t) = factor d σ E * vol U :=
    layer_weyl d (vol U) hs hE
  have hd' : deficit U σ E = freq U σ (Real.sqrt E) := by rw [freq_def U _ hE]; rfl
  change (∫ t in (0:ℝ)..E, layer σ E t * countGap U t) = factor d σ E * deficit U σ E at he
  simp_rw [mul_left_comm (layer σ E _) c _] at h
  rw [intervalIntegral.integral_const_mul, hw', he, hd'] at h
  have hv := hU.vol_pos
  have heq : c * (factor d σ E * vol U) = factor d σ E * (freq U 1 (Real.sqrt E)/8) := by
    unfold c; field_simp
  rw [heq] at h
  exact le_of_mul_le_mul_left h (fac_pos d hs.le hE)

end Records
end Drum
end
