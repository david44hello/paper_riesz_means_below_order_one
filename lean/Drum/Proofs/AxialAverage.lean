-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialNormalize
public import Drum.Proofs.AxialPartial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

theorem average : SectionAverage := by
  intro d hd R U ho hb
  obtain ⟨hv,he⟩ := slice_volume R ho hb
  obtain ⟨ht,hq⟩ := transverse_integral hd R ho hb
  have hf : (fun t => density d (sectionAt R U t)) =
      fun t => π * weylConst 0 d * (vol (sectionAt R U t) + transverse R U t) :=
    funext fun t => density_normalized hd R (open_section R ho t) (bounded_section R hb t)
  rw [hf]
  refine ⟨(hv.add ht).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hv ht,he,hq]

end Axial
end Drum
end
