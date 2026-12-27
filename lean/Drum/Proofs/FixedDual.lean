-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

public import Drum.Proofs.FixedBV

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Fixed

variable {d : ℕ} {U : Set (Euc d)} {h : ℝ}

/-! ### Dual definition of directional variation -/

variable {f g : Euc d → ℝ}

def Test (f : Euc d → ℝ) : Prop := ContDiff ℝ 1 f ∧ HasCompactSupport f

theorem Test.diff (hf : Test f) : Differentiable ℝ f := hf.1.differentiable one_ne_zero

theorem Test.int (hf : Test f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

theorem Test.pd_int (hf : Test f) (i : Fin d) : Integrable (pd i f) :=
  ((hf.1.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := EuclideanSpace.single i 1))).integrable_of_hasCompactSupport
      ((hf.2.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) rfl)

theorem Test.const_mul (hf : Test f) (c : ℝ) : Test (fun x => c * f x) :=
  ⟨contDiff_const.mul hf.1, hf.2.comp_left (g := fun y => c * y) (mul_zero c)⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem compact_sum {E : Type*} [AddCommGroup E] {ι : Type*}
    (s : Finset ι) {v : ι → Euc d → E} (hv : ∀ i ∈ s, HasCompactSupport (v i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using! (HasCompactSupport.zero : HasCompactSupport (0 : Euc d → E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv _ (Finset.mem_insert_self ..)).add (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

theorem Test.sum {ι : Type*} (s : Finset ι) {v : ι → Euc d → ℝ} (hv : ∀ i ∈ s, Test (v i)) :
    Test (fun x => ∑ i ∈ s, v i x) :=
  ⟨ContDiff.sum (fun i hi => (hv i hi).1), compact_sum s fun i hi => (hv i hi).2⟩

/-- The vector of integrals of the partial derivatives on U. -/
def moment (U : Set (Euc d)) (f : Euc d → ℝ) : Euc d :=
  WithLp.toLp 2 (fun i => ∫ x in U, pd i f x)

@[simp] theorem moment_apply (U : Set (Euc d)) (f : Euc d → ℝ) (i : Fin d) :
    moment U f i = ∫ x in U, pd i f x := rfl

theorem moment_const_mul (U : Set (Euc d)) (hf : Test f) (c : ℝ) :
    moment U (fun x => c * f x) = c • moment U f := by
  ext i
  change (∫ x in U, pd i (fun y => c * f y) x) = c * ∫ x in U, pd i f x
  rw [← integral_const_mul]
  simp only [pd, fderiv_const_mul (hf.diff _)]
  rfl

theorem moment_sub (U : Set (Euc d)) (hf : Test f) (hg : Test g) :
    moment U (f - g) = moment U f - moment U g := by
  ext i
  change (∫ x in U, pd i (f - g) x) = (∫ x in U, pd i f x) - ∫ x in U, pd i g x
  rw [← integral_sub (hf.pd_int i).integrableOn (hg.pd_int i).integrableOn]
  simp only [pd, fderiv_sub (hf.diff _) (hg.diff _)]
  rfl

theorem moment_sum (U : Set (Euc d)) {ι : Type*} (s : Finset ι)
    {v : ι → Euc d → ℝ} (hv : ∀ i ∈ s, Test (v i)) :
    moment U (fun x => ∑ i ∈ s, v i x) = ∑ i ∈ s, moment U (v i) := by
  ext j
  have he := map_sum (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ) (fun i => moment U (v i)) s
  change (∑ i ∈ s, moment U (v i)) j = ∑ i ∈ s, moment U (v i) j at he
  rw [he]
  simp only [moment_apply]
  rw [← integral_finsetSum s (fun i hi => ((hv i hi).pd_int j).integrableOn)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold pd
  rw [fderiv_fun_sum (fun i hi => (hv i hi).diff x)]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
    (fun i => fderiv ℝ (v i) x) s

theorem dot_eq (v z : Euc d) : ⟪v, z⟫ = ∑ i, v i * z i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem basis_decomp (z : Euc d) :
    (∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ)) = z := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z

theorem moment_dot (U : Set (Euc d)) (hf : Test f) (z : Euc d) :
    ⟪z, moment U f⟫ = ∫ x in U, fderiv ℝ f x z := by
  rw [dot_eq]
  simp only [moment_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => ((hf.pd_int i).integrableOn.const_mul (z i)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simpa [pd, map_sum] using congrArg (fderiv ℝ f x) (basis_decomp z)

theorem divField_scale (hf : Test f) (v : Euc d) (x : Euc d) :
    divField (fun y => f y • v) x = fderiv ℝ f x v := by
  have hp (i : Fin d) : pd i (fun y => (f y • v) i) x = v i * pd i f x := by
    change pd i (fun y => f y * v i) x = _
    simp only [mul_comm (f _) (v i), pd, fderiv_const_mul (hf.diff x)]
    rfl
  simp only [divField, hp]
  simpa [pd, map_sum] using congrArg (fderiv ℝ f x) (basis_decomp v)

theorem divField_le (hv : variation U < ⊤) {φ : Euc d → Euc d}
    (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in U, divField φ x) ≤ (variation U).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp
  exact le_iSup (fun ψ : {φ : Euc d → Euc d // ContDiff ℝ 1 φ ∧
        HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1} => ENNReal.ofReal (∫ x in U, divField ψ.val x))
      ⟨φ, hc, hk, hb⟩

theorem moment_bound_one (hv : variation U < ⊤) (hf : Test f) (hb : ∀ x, |f x| ≤ 1) :
    ‖moment U f‖ ≤ (variation U).toReal := by
  let v := ‖moment U f‖⁻¹ • moment U f
  have h1 : ‖v‖ ≤ 1 := by
    by_cases h0 : moment U f = 0
    · simp [v, h0]
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have h2 : ⟪v, moment U f⟫ = ‖moment U f‖ := by
    by_cases h0 : moment U f = 0
    · simp [h0]
    unfold v
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h0)]
  have hc : ContDiff ℝ 1 (fun y => f y • v) := hf.1.smul (contDiff_const (c := v))
  have hk : HasCompactSupport (fun y => f y • v) := hf.2.smul_right (f' := fun _ => v)
  rw [← h2, moment_dot U hf]
  simp_rw [← divField_scale hf v]
  refine divField_le hv hc hk fun x => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hb x)

theorem moment_bound (hv : variation U < ⊤) (hf : Test f) {c : ℝ}
    (hc : 0 < c) (hb : ∀ x, |f x| ≤ c) : ‖moment U f‖ ≤ c * (variation U).toReal := by
  have he := moment_bound_one hv (hf.const_mul c⁻¹) (fun x => by
    rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
    exact hb x)
  rw [moment_const_mul U hf, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc,
    inv_mul_le_iff₀ hc] at he
  exact he

end Fixed
end Drum
end
