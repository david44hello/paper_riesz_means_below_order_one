-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

/-- The finite orthonormal-list formulation of a squared Hilbert-Schmidt
bound. Using real Hilbert spaces avoids doubling the number of constraints. -/
def SquareBound {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : H →ₗ[ℝ] Y) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → H), Orthonormal ℝ f → ∑ i, ‖B (f i)‖^2 ≤ c

section Joint
variable {V H Y : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {B : H →ₗ[ℝ] Y} {c : ℝ}

def Bad (B : H →ₗ[ℝ] Y) (n : ℕ) : Prop :=
  ∃ f : Fin n → H, Orthonormal ℝ f ∧ ∀ i, 4/9 < ‖B (f i)‖^2

theorem bad_bound (h : SquareBound B c) {n : ℕ} (hb : Bad B n) :
    (n:ℝ) * (4/9) ≤ c := by
  obtain ⟨f,hf,hw⟩ := hb
  calc
    _ = ∑ _ : Fin n, (4/9:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (hw i).le)
    _ ≤ _ := h n f hf

theorem maximal_bad (h : SquareBound B c) :
    ∃ n, Bad B n ∧ ¬Bad B (n+1) := by
  have hz : Bad B 0 := ⟨Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i,
    fun i => Fin.elim0 i⟩
  let N := ⌈(9:ℝ)/4*c⌉₊
  have hu (k) (hk : Bad B k) : k ≤ N := by
    have hle : (k:ℝ) ≤ N :=
      (show (k:ℝ) ≤ 9/4*c by linarith [bad_bound h hk]).trans (Nat.le_ceil _)
    exact_mod_cast hle
  refine ⟨Nat.findGreatest (Bad B) N, Nat.findGreatest_spec (Nat.zero_le _) hz, ?_⟩
  intro hs
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (hu _ hs) hs)

theorem bound_orthogonal {n : ℕ} {f : Fin n → H} (hf : Orthonormal ℝ f)
    (hb : ∀ i, 4/9 < ‖B (f i)‖^2) (hmax : ¬Bad B (n+1)) {z : H}
    (hz : ∀ i, ⟪f i,z⟫ = 0) : 3/2 * ‖B z‖^2 ≤ 2/3 * ‖z‖^2 := by
  by_cases h : z = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  let y := ‖z‖⁻¹ • z
  have hy : ‖y‖ = 1 := by
    simp [y,norm_smul,h]
  have hy' (i) : ⟪f i,y⟫ = 0 := by simp [y,real_inner_smul_right,hz]
  have hgood : ‖B y‖^2 ≤ 4/9 := by
    by_contra! hn
    apply hmax
    refine ⟨Fin.cons y f, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [real_inner_self_eq_norm_sq,hy]
      · rename_i i
        simp [real_inner_comm (f i) y,hy',Ne.symm (Fin.succ_ne_zero i)]
      · simp [hy']
      · simp [orthonormal_iff_ite.mp hf]
    · intro i
      cases i using Fin.cases
      · simpa using hn
      · simpa using hb _
  rw [show B y = ‖z‖⁻¹ • B z from map_smul B _ _,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)] at hgood
  field_simp at hgood
  linarith

/-- Greedy real orthogonal extraction replaces a singular-value
decomposition. The discarded codimension costs at most 9/4 times
the squared kernel norm. The input map may have a kernel. -/
theorem joint (A : V →ₗ[ℝ] H) (h : SquareBound B c) :
    ∃ W : Submodule ℝ V,
      (Module.finrank ℝ V : ℝ) ≤ Module.finrank ℝ W + 9/4*c ∧
      ∀ v ∈ W, 3/2 * ‖B (A v)‖^2 ≤ 2/3 * ‖A v‖^2 := by
  obtain ⟨n,hn,hm⟩ := maximal_bad h
  have hb := bad_bound h hn
  obtain ⟨f,hf,hw⟩ := hn
  let D : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => ((innerₗ H) (f i)).comp A)
  refine ⟨D.ker,?_,fun v hv => bound_orthogonal hf hw hm (z := A v) ?_⟩
  · have hr : Module.finrank ℝ D.range ≤ n := by
      simpa using (Submodule.finrank_le D.range)
    have he := D.finrank_range_add_finrank_ker
    have hle : Module.finrank ℝ V ≤ Module.finrank ℝ D.ker + n := by omega
    have hle' : (Module.finrank ℝ V:ℝ) ≤ Module.finrank ℝ D.ker + (n:ℝ) := by exact_mod_cast hle
    linarith
  · intro i
    exact congrFun (LinearMap.mem_ker.mp hv) i
end Joint

end Axial
end Drum
end
