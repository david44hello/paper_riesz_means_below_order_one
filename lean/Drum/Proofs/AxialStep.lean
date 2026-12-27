-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialAngles

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable {P : Pair E} {Q : Pair (E × ℝ)} {l : E →ₗ[ℝ] ℝ} {c k : ℝ}

/-- One displacement with length parameter c. k is 1 plus a positive
regularization, so the endpoint form is definite on the whole history. -/
structure Step (P : Pair E) (Q : Pair (E × ℝ)) (l : E →ₗ[ℝ] ℝ) (c k : ℝ) : Prop where
  cost : 0 < c
  kp : 0 < k
  nextA : ∀ x y : E × ℝ, Q.A x y = P.A x.1 y.1 + x.2 * y.2/c -
    c * (l x.1 + k*x.2/2) * (l y.1 + k*y.2/2)
  nextB : ∀ x y : E × ℝ, Q.B x y = P.B x.1 y.1 + l x.1 * y.2 + x.2 * l y.1 + k*x.2*y.2

namespace Step
variable [FiniteDimensional ℝ E] (D : Diag P) (D' : Diag Q)

theorem monotone (h : Step P Q l c k) (s : ℝ) :
    (D.below s).card ≤ (D'.below s).card := by
  let L := (LinearMap.inl ℝ E ℝ).comp (D.negativeSpace s)
  have hi : ∀ v, v ≠ 0 → Negative Q s (L v) := by
    intro v hv
    have hn := D.index_lower s v hv
    unfold Negative at hn ⊢
    rw [h.nextA,h.nextB]
    simp only [L,LinearMap.comp_apply,LinearMap.inl_apply,zero_mul,mul_zero,add_zero,
      zero_div]
    nlinarith [mul_nonneg h.cost.le (sq_nonneg (l (D.negativeSpace s v)))]
  simpa using D'.index_upper s L hi

theorem interlace (h : Step P Q l c k) (s : ℝ) :
    (D'.below s).card ≤ (D.below s).card + 2 := by
  let Z := D'.negativeSpace s
  let T := ((l.comp (LinearMap.fst ℝ E ℝ)).prod (LinearMap.snd ℝ E ℝ)).comp Z
  let L := ((LinearMap.fst ℝ E ℝ).comp Z).comp T.ker.subtype
  have hi : ∀ v, v ≠ 0 → Negative P s (L v) := by
    intro v hv
    have hne : v.val ≠ 0 := fun h0 => hv (Subtype.ext h0)
    have hn := D'.index_lower s v.val hne
    have hh : (l (Z v.val).1,(Z v.val).2) = ((0:ℝ),0) := LinearMap.mem_ker.mp v.property
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    change Q.A (Z v.val) (Z v.val) < s * Q.B (Z v.val) (Z v.val) at hn
    rw [h.nextA,h.nextB,h1,h2] at hn
    simpa [Negative,L] using hn
  have hl := D.index_upper s L hi
  have hr : Module.finrank ℝ T.range ≤ 2 := by simpa [Module.finrank_prod] using T.range.finrank_le
  have he := T.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi,Fintype.card_coe] at he
  omega

theorem angle_gap (h : Step P Q l c k) :
    0 ≤ phase D' - phase D ∧ phase D' - phase D ≤ 2*π :=
  phase_bounds D D' (fun s => ⟨monotone D D' h s,interlace D D' h s⟩)
end Step

end Flow

end Axial
end Drum
end
