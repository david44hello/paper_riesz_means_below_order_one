-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialKernel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

def exterior (d : ℕ) := {p : Euc d | 1 ≤ ‖rad p‖}
theorem exterior_meas (d : ℕ) : MeasurableSet (exterior d) :=
  measurableSet_le measurable_const (by unfold rad; fun_prop)

def clipK (s : Set (Euc d)) (k : Euc d → Euc d → ℂ) (q p : Euc d) :=
  s.indicator (fun t => k t p) q

theorem clip_cost {s : Set (Euc d)} (hs : MeasurableSet s) {k : Euc d → Euc d → ℂ}
    (hk : squareK k) : squareK (clipK s k) := by
  let S : Set (Euc d × Euc d) := Prod.fst ⁻¹' s
  have hm : MeasurableSet S := measurable_fst hs
  have he : Function.uncurry (clipK s k) = S.indicator (Function.uncurry k) := by
    funext x
    by_cases h : x.1 ∈ s <;> simp [Function.uncurry,clipK,S,h]
  constructor
  · rw [he]; exact hk.1.indicator hm
  · refine hk.2.mono' ?_ (ae_of_all _ fun x => ?_)
    · change AEStronglyMeasurable (fun x => ‖Function.uncurry (clipK s k) x‖^2) _
      rw [he]
      exact ((hk.1.indicator hm).norm.pow_const _).aestronglyMeasurable
    · by_cases h : x.1 ∈ s <;> simp [clipK,h]

theorem split_cost {s : Set (Euc d)} (hs : MeasurableSet s) {k : Euc d → Euc d → ℂ}
    (hk : squareK k) : massK (clipK sᶜ k) + massK (clipK s k) = massK k := by
  unfold massK
  rw [← integral_add (μ := volume.prod volume) (clip_cost hs.compl hk).2 (clip_cost hs hk).2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x.1 ∈ s <;> simp [clipK,h]

theorem exterior_id (U : Set (Euc d)) (q p : Euc d) :
    clipK (exterior d) (inK U) q p = -clipK (exterior d) (planeK U) q p := by
  by_cases h : q ∈ exterior d
  · have hq : 1 ≤ ‖rad q‖ := h
    have he : hemi q = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
    have he' : hemi p / low p = low p := by
      have hl : (low p)^2 = hemi p := Real.sq_sqrt (by unfold hemi; positivity)
      rw [← hl]; by_cases hc : low p = 0
      · rw [hc]; simp
      · field_simp
    simp [clipK,h,inK,planeK,he,neg_div]
    left
    exact_mod_cast he'
  · simp [clipK,h]

theorem cross_cost (U : Set (Euc d)) :
    massK (clipK (exterior d) (inK U)) = massK (clipK (exterior d) (planeK U)) := by
  unfold massK
  simp_rw [exterior_id,norm_neg]

end Axial
end Drum
end
