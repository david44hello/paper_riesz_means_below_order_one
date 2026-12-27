-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileShift

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Chart selection. Bad indices cause no definitional exceptions. A
zero perimeter uses the Dirac fallback in normalMeasure. -/

def chosen (U : ℕ → Set (Euc d)) : ℕ → Euc d → ℝ := Classical.epsilon (Approximate U)

theorem chosen_spec (h : Recovery d) {U : ℕ → Set (Euc d)} (hU : ∀ i, IsFiniteVolOpen (U i))
    (hf : Flat U) : Approximate U (chosen U) :=
  Classical.epsilon_spec (show ∃ v, Approximate U v from h U hU hf)

def coords (hd : 1 ≤ d) (U : ℕ → Set (Euc d)) : Coordinates d where
  s i := signedHeight (U i) i
  n i := direction hd (U i)
  unit _ _ := norm_unit hd _
  ν i := normalMeasure hd (chosen U i)
  normal _ := normal_law hd _

def charts (hd : 1 ≤ d) : Charts d :=
  ⟨cdf,cdf_mono,cdf_lip,cdf_half,coords hd⟩

theorem shift_proof (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d) (h : Recovery d) :
    FixedShift (charts hd) := by
  intro U hU hf
  refine ⟨fun i x => height_sign (U i) i x,?_⟩
  intro z ε he
  have H := fun b => fail_negligible hd hp hr hU hf (chosen_spec h hU hf) b z he
  have hm := negligible_union (scale_pos hf) (H true) (H false)
  refine ⟨_,hm.1,hm.2,?_⟩
  intro i x hx
  have hx' (b : Bool) (hy : x ∈ side b (U i)) (hnot : x ∉ sideFailures hd (U i) b i z ε) :
      |gaussianAverage (U i) 1 (x+z) - cdf (signedHeight (U i) i x +
        ⟪z,direction hd (U i) x⟫)| < ε := by
    rw [height_on_side _ b i hy]
    exact lt_of_not_ge fun he' => hnot ⟨hy,he'⟩
  by_cases hy : x ∈ U i
  · exact hx' true hy (fun he' => hx (Or.inl he'))
  · exact hx' false hy (fun he' => hx (Or.inr he'))

end Profile
end Drum
end
