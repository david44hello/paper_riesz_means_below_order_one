-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialAdapt

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {V H G Y : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {n : ℕ}

theorem telescope (a : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (a i.succ - a i.castSucc)) = a (Fin.last n) - a 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [(Fin.sum_univ_succ a).symm.trans (Fin.sum_univ_castSucc a)]

/-- Total variation from zero and back pays twice the value at any node. -/
theorem two_crossings (a : Fin (n+1) → ℝ) (a0 : a 0 = 0) (an : a (Fin.last n) = 0)
    (k : Fin (n+1)) :
    2 * a k ≤ ∑ i : Fin n, |a i.succ - a i.castSucc| := by
  let b := fun j => a (min j k)
  calc
    _ = 2 * (b (Fin.last n) - b 0) - (a (Fin.last n) - a 0) := by
      simp [b,a0,an,min_eq_right (Fin.le_last k),min_eq_left (Fin.zero_le k)]
    _ = ∑ i : Fin n, (2 * (b i.succ - b i.castSucc) - (a i.succ - a i.castSucc)) := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,telescope,telescope]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he : i.succ.val = i.castSucc.val + 1 := rfl
      by_cases hi : i.succ ≤ k
      · simp only [b,min_eq_left hi,min_eq_left (show i.castSucc ≤ k by omega)]
        linarith [le_abs_self (a i.succ - a i.castSucc)]
      · simp only [b,min_eq_right (show k ≤ i.succ by omega),
          min_eq_right (show k ≤ i.castSucc by omega)]
        linarith [neg_le_abs (a i.succ - a i.castSucc)]

theorem two_inner {h : ℝ} (hh : 0 < h) (a b : H) :
    |2 * ⟪a,b⟫| ≤ ‖a‖^2 / h + h * ‖b‖^2 := by
  have hp := sq_nonneg ‖a+h • b‖
  have hm := sq_nonneg ‖a-h • b‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hp
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hm
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem norm_mid (x y : H) : 2 * ‖mid x y‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
  have hm := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at hm
  rw [mid,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real]
  linarith

abbrev ListSpace (H : Type) (n : ℕ) := PiLp 2 (fun _ : Fin n => H)
def stack (u : Fin n → V →ₗ[ℝ] H) : V →ₗ[ℝ] ListSpace H n where
  toFun v := WithLp.toLp 2 (fun i => u i v)
  map_add' v w := by ext i; exact map_add (u i) v w
  map_smul' c v := by ext i; exact map_smul (u i) c v

theorem norm_stack (u : Fin n → V →ₗ[ℝ] H) (v : V) :
    ‖stack u v‖^2 = ∑ i, ‖u i v‖^2 := PiLp.norm_sq_eq_of_L2 _ _

def bundle (a b : V →ₗ[ℝ] H) : V →ₗ[ℝ] WithLp 2 (H × H) where
  toFun v := WithLp.toLp 2 (a v,b v)
  map_add' v w := by simp [← WithLp.toLp_add]
  map_smul' c v := by simp [← WithLp.toLp_smul]

theorem norm_bundle (a b : V →ₗ[ℝ] H) (v : V) :
    ‖bundle a b v‖^2 = ‖a v‖^2 + ‖b v‖^2 := WithLp.prod_norm_sq_eq_of_L2 _

theorem orth_sum {k : ℕ} {f : Fin k → H} (hf : Orthonormal ℝ f) (a : Fin k → ℝ) :
    ‖∑ i, a i • f i‖^2 = ∑ i, (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact normal_sum (D := innerₗ H) (orthonormal_iff_ite.mp hf) a

theorem half_short {A : V →ₗ[ℝ] G} {C : V →ₗ[ℝ] H} (h : ∀ v, 2*‖C v‖^2 ≤ ‖A v‖^2)
    {k : ℕ} (f : Fin k → V) (hf : Orthonormal ℝ (A ∘ f)) :
    Short (fun i => √2 • C (f i)) := by
  intro a
  simp_rw [smul_comm _ (√2),← Finset.smul_sum, ← map_smul, ← map_sum]
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  refine (h _).trans_eq ?_
  rw [map_sum]; simp_rw [map_smul]
  exact orth_sum hf a

/-- A joint estimate on real finite trials. The components of C may be
evaluations at distinct heights, with no orthogonality between them. -/
theorem many (A : V →ₗ[ℝ] G) (C : Fin n → V →ₗ[ℝ] H)
    (B : Fin n → V →ₗ[ℝ] Y) {h : ℝ} (hh : 0 < h)
    (p : Fin n → ℝ) (hp : ∀ i, FrameBound (C i) (B i) (p i))
    (he : ∀ i v, 2 * ‖C i v‖^2 ≤ ‖A v‖^2) :
    ∃ W : Submodule ℝ V,
      (Module.finrank ℝ V:ℝ) ≤ Module.finrank ℝ W + 9/4 * ∑ i, h * p i / 2 ∧
      ∀ v ∈ W, 3/2 * (∑ i, h * ‖B i v‖^2) ≤ 2/3 * ‖A v‖^2 := by
  let R := A.rangeRestrict
  have hr : Function.Surjective R := by
    rintro ⟨y,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨D,hD⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have had (y : A.range) : A (D y) = y := congrArg Subtype.val (DFunLike.congr_fun hD y)
  let T := stack (fun i => √h • ((B i).comp D))
  have ht (u : A.range) : ‖T u‖^2 = ∑ i, h * ‖B i (D u)‖^2 := by
    unfold T
    rw [norm_stack]
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,Real.sq_sqrt hh.le]
  have hsq : SquareBound T (∑ i, h*p i/2) := by
    intro k f hf
    have hfa : Orthonormal ℝ (A ∘ (D ∘ f)) := by
      have hfun : A ∘ (D ∘ f) = A.range.subtypeₗᵢ ∘ f := funext fun i => had _
      rw [hfun]; exact hf.comp_linearIsometry _
    simp_rw [ht]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsh : Short ((C i) ∘ (fun j => √2 • D (f j))) := by
      simp only [Function.comp_def,map_smul]
      exact half_short (he i) (D ∘ f) hfa
    have hi := hp i k (fun j => √2 • D (f j)) hsh
    simp only [Function.comp_apply,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← Finset.mul_sum] at hi
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hi hh.le]
  obtain ⟨W,hdim,hw⟩ := joint R hsq
  refine ⟨W,hdim,fun v hv => ?_⟩
  have heq (i) : B i (D (R v)) = B i v := by
    have h := he i (D (R v) - v)
    rw [map_sub A,had,show (R v).val = A v from rfl,sub_self,norm_zero] at h
    have hz : ‖C i (D (R v)-v)‖ = 0 := by nlinarith [norm_nonneg (C i (D (R v)-v))]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact frame_ker _ _ (hp i) (norm_eq_zero.mp hz))
  have h := hw v hv
  simp_rw [ht,heq] at h
  exact h

end Axial
end Drum
end
