-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Use positive-shift resolvents on fixed bounded subsets to prevent loss of mass.
module
public import HeatDomain.Weights
public import HeatDomain.Escape
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

theorem tendsto_vol (hv : volume U ≠ ⊤) :
    Tendsto (fun n => vol (sectionAt U n)) atTop (𝓝 (vol U)) := by
  have he : (⋃ n, sectionAt U n) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
      exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
  have h := tendsto_measure_iUnion_atTop (μ := volume) (section_mono U)
  rw [he] at h
  exact (ENNReal.tendsto_toReal hv).comp h

theorem volume_le_bound {W : ℕ → ℝ} (hw : Weights U W) (hn : ∀ k, 0 ≤ eigenvalue U k)
    {C : ℝ} (hC : ∀ s, 0 < s → recovered U s ≤ C) : vol U ≤ C := by
  rw [← hw.mass.tsum_eq]
  refine hw.mass.summable.tsum_le_of_sum_le fun F => ?_
  let g := fun (s : ℝ) k => W k * (1 + s * eigenvalue U k)⁻¹
  have hlim (k : ℕ) : Tendsto (fun s => g s k) (𝓝[>] 0) (𝓝 (W k)) := by
    have hc : ContinuousAt (fun s => g s k) 0 := by
      unfold g
      fun_prop (disch := norm_num)
    simpa [g] using hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  refine le_of_tendsto (tendsto_finsetSum F (fun k _ => hlim k)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have he := hw.resolvent s hs
  refine (he.summable.sum_le_tsum F (fun k _ => ?_)).trans (he.tsum_eq.trans_le (hC s hs))
  exact mul_nonneg (hw.nonneg k) (inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg hs.le (hn k))))

theorem summable_test {W : ℕ → ℝ} (hw : ∀ k, 0 ≤ W k) (hs : Summable W)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) :
    Summable (fun k => W k * f k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (hf k).1)
    (fun k => mul_le_of_le_one_right (hw k) (hf k).2) hs

theorem resolver_below_mass {W : ℕ → ℝ} (hw : ∀ k, 0 ≤ W k) (hs : Summable W)
    (hn : ∀ k, 0 ≤ eigenvalue U k) (h : 0 < s)
    (he : HasSum (fun k => W k * (1 + s * eigenvalue U k)⁻¹) (recovered U s)) :
    recovered U s ≤ ∑' k, W k := by
  exact hasSum_le (fun k => mul_le_of_le_one_right (hw k)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg h.le (hn k))))) he hs.hasSum

end HeatDomain
