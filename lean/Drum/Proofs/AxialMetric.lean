-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialJoint

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {H G Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A real orthogonal projection onto the exterior spectrum. -/
structure Exterior (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  M : H →ₗ[ℝ] H
  idem : ∀ u, M (M u) = M u
  symm : ∀ u v, ⟪M u,v⟫ = ⟪u,M v⟫

namespace Exterior
variable (P : Exterior H)

def A : H →ₗ[ℝ] H := LinearMap.id + ((√3)⁻¹ - 1) • P.M
def R : H →ₗ[ℝ] H := LinearMap.id + (√3 - 1) • P.M

theorem inner_M (u : H) : ⟪u,P.M u⟫ = ‖P.M u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,P.symm, P.idem]

theorem R_A (u : H) : P.R (P.A u) = u := by
  have hs : (0:ℝ) < √3 := by positivity
  simp only [R,A,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,map_add,map_smul,P.idem]
  rw [smul_add,smul_smul,← add_assoc, add_assoc u,← add_smul,add_assoc u,← add_smul]
  rw [show √3-1+((√3)⁻¹-1)+((√3)⁻¹-1)*(√3-1) = (0:ℝ) by field_simp; ring,zero_smul,add_zero]

theorem A_R (u : H) : P.A (P.R u) = u := by
  have hs : (0:ℝ) < √3 := by positivity
  simp only [R,A,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,map_add,map_smul,P.idem]
  rw [smul_add,smul_smul,← add_assoc,add_assoc u,← add_smul,add_assoc u,← add_smul]
  rw [show (√3)⁻¹-1+(√3-1)+(√3-1)*((√3)⁻¹-1) = (0:ℝ) by field_simp; ring,zero_smul,add_zero]

theorem symm_R (u v : H) : ⟪P.R u,v⟫ = ⟪u,P.R v⟫ := by
  simp only [R,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,P.symm]

theorem shift_norm (u : H) (c : ℝ) :
    ‖u + c • P.M u‖^2 = ‖u‖^2 + (2*c+c^2) * ‖P.M u‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,P.inner_M,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  ring

theorem norm_A (u : H) : ‖P.A u‖^2 = ‖u‖^2 - 2/3*‖P.M u‖^2 := by
  have hs : (0:ℝ) < √3 := by positivity
  change ‖u + ((√3)⁻¹-1) • P.M u‖^2 = _
  rw [P.shift_norm, show 2*((√3)⁻¹-1)+((√3)⁻¹-1)^2 = -(2:ℝ)/3 by
    field_simp; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]]
  ring

theorem norm_R (u : H) : ‖P.R u‖^2 = ‖u‖^2 + 2*‖P.M u‖^2 := by
  change ‖u + (√3-1) • P.M u‖^2 = _
  rw [P.shift_norm, show 2*(√3-1)+(√3-1)^2 = (2:ℝ) by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]]

theorem norm_R_le (u : H) : ‖P.R u‖^2 ≤ 3*‖u‖^2 := by
  rw [P.norm_R]
  nlinarith [P.shift_norm u (-1),sq_nonneg ‖u + (-1:ℝ) • P.M u‖]

end Exterior

/-- Transpose a square bound using only the span of the finite output list.
Adjointness is needed just at the displayed input vectors. -/
theorem transpose_sum {n : ℕ} {f : Fin n → H} {g : Fin n → G} {B : G →ₗ[ℝ] H}
    {c : ℝ} (hf : Orthonormal ℝ f) (hb : SquareBound B c)
    (hadj : ∀ i z, ⟪g i,z⟫ = ⟪f i,B z⟫) : ∑ i, ‖g i‖^2 ≤ c := by
  let Z := Submodule.span ℝ (Set.range g)
  have hfin : Module.Finite ℝ Z := Module.Finite.span_of_finite ℝ (Set.finite_range g)
  let m := Module.finrank ℝ Z
  let b := stdOrthonormalBasis ℝ Z
  let u : Fin m → G := Z.subtypeₗᵢ ∘ b
  have hu : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry _
  have he (i : Fin n) : ‖g i‖^2 = ∑ j, ‖⟪f i,B (u j)⟫‖^2 := by
    let v : Z := ⟨g i, Submodule.subset_span (Set.mem_range_self i)⟩
    have h := (b.sum_inner_mul_inner v v).symm
    rw [real_inner_self_eq_norm_sq] at h
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [real_inner_comm v,← hadj,Real.norm_eq_abs,sq_abs,sq]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  exact le_trans (Finset.sum_le_sum fun j _ => hf.sum_inner_products_le (B (u j))) (hb m u hu)

/-- Apply Bessel to the inverse kinetic square root on the section kernel.
This bounds the kinetic trace directly, without a trace-norm limit. -/
theorem metric_trace (P : Exterior H) (S : H →ₗ[ℝ] G) (B : G →ₗ[ℝ] H)
    {t c : ℝ} (ht : SquareBound B t) (hc : SquareBound (P.M.comp B) c)
    {n : ℕ} {f : Fin n → H} (hf : Orthonormal ℝ f)
    (hadj : ∀ i z, ⟪S (P.R (f i)),z⟫ = ⟪P.R (f i),B z⟫) :
    ∑ i, ‖S (P.R (f i))‖^2 ≤ t + 2*c := by
  have h : SquareBound (P.R.comp B) (t + 2*c) := by
    intro k u hu
    simp only [LinearMap.comp_apply,P.norm_R,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add (ht k u hu) (mul_le_mul_of_nonneg_left (hc k u hu) (by norm_num))
  exact transpose_sum hf h (fun i z => (hadj i z).trans (P.symm_R _ _))

end Axial
end Drum
end
