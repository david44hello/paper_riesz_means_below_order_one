-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransversePlane

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ}

theorem pd_line {F : Euc n → ℝ} (h : Differentiable ℝ F) (i : Fin n) (x : Euc n) :
    HasDerivAt (fun r : ℝ => F (x + r • EuclideanSpace.single i 1)) (pd i F x) 0 := by
  let e : Euc n := EuclideanSpace.single i 1
  have hh : HasDerivAt (fun r : ℝ => x + r • e) e 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have hh' := (h (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
  simp only [zero_smul, add_zero, Function.comp_def] at hh'
  exact hh'

theorem insert_add_single (i : Fin (n+1)) (t : ℝ) (y : Euc n) (j : Fin n) (r : ℝ) :
    insert i t (y + r • EuclideanSpace.single j 1) =
      insert i t y + r • EuclideanSpace.single (i.succAbove j) 1 := by
  ext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, PiLp.single_apply]

theorem pd_slice {w : Euc (n+1) → ℝ} (hw : Differentiable ℝ w)
    (i : Fin (n+1)) (t : ℝ) (y : Euc n) (j : Fin n) :
    pd j (fun z => w (insert i t z)) y = pd (i.succAbove j) w (insert i t y) := by
  have h := pd_line (hw.comp (insert_smooth (k := 1) i t).differentiable_one) j y
  simp only [Function.comp_apply, insert_add_single] at h
  exact h.unique (pd_line hw _ _)

abbrev Smooth {k : ℕ} (g : Euc k → ℝ) := ContDiff ℝ (∞ : WithTop ℕ∞) g

theorem pd_smooth {f : Euc n → ℝ} (hf : Smooth f) (i : Fin n) : Smooth (pd i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem pd_mul (i : Fin n) {u v : Euc n → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (x : Euc n) :
    pd i (fun z => u z * v z) x = pd i u x * v x + u x * pd i v x :=
  (pd_line (hu.mul hv) i x).unique (by
    have h := (pd_line hu i x).mul (pd_line hv i x)
    simp only [zero_smul, add_zero] at h
    exact h)

theorem pd_sub (i : Fin n) {u v : Euc n → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (x : Euc n) :
    pd i (fun z => u z - v z) x = pd i u x - pd i v x :=
  (pd_line (hu.sub hv) i x).unique ((pd_line hu i x).sub (pd_line hv i x))

theorem compact_mul {u v : Euc n → ℝ} (hu : HasCompactSupport u)
    (hc : Continuous u) (hv : Continuous v) : Integrable (fun x => u x * v x) :=
  (show Continuous (fun x => u x * v x) from hc.mul hv).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport u) from hu)
      (fun x hx => subset_tsupport u (fun he => hx (by simp [show u x = 0 from he]))))

theorem pd_parts {u v : Euc n → ℝ} (hu : HasCompactSupport u)
    (hc : Smooth u) (hv : Smooth v) (i : Fin n) :
    (∫ y, pd i u y * v y) = -(∫ y, u y * pd i v y) := by
  have hp : HasCompactSupport (pd i u) := hu.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := v) (v := EuclideanSpace.single i 1)
    (compact_mul hp (pd_smooth hc i).continuous hv.continuous)
    (compact_mul hu hc.continuous (pd_smooth hv i).continuous)
    (compact_mul hu hc.continuous hv.continuous)
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  change (∫ x, u x * pd i v x) = -(∫ x, pd i u x * v x) at h
  rw [h, neg_neg]

def lap (u : Euc n → ℝ) (x : Euc n) := ∑ j, pd j (pd j u) x

def applyGrad (w u : Euc n → ℝ) (x : Euc n) := ∑ j, pd j w x * pd j u x

def bracket (u v : Euc n → ℝ) (j : Fin n) (x : Euc n) :=
  u x * pd j v x - pd j u x * v x

theorem bracket_smooth {u v : Euc n → ℝ} (hu : Smooth u) (hv : Smooth v) (j : Fin n) :
    Smooth (bracket u v j) :=
  (hu.mul (pd_smooth hv j)).sub ((pd_smooth hu j).mul hv)

theorem bracket_deriv {u v : Euc n → ℝ} (hu : Smooth u) (hv : Smooth v)
    (j : Fin n) (x : Euc n) :
    pd j (bracket u v j) x = u x * pd j (pd j v) x - pd j (pd j u) x * v x := by
  have h1 := hu.differentiable (by simp)
  have h2 := hv.differentiable (by simp)
  have h3 := (pd_smooth hu j).differentiable (by simp)
  have h4 := (pd_smooth hv j).differentiable (by simp)
  unfold bracket
  erw [pd_sub j (h1.mul h4) (h3.mul h2), pd_mul j h1 h4, pd_mul j h3 h2]
  ring


theorem transverse_parts {w u v : Euc n → ℝ} (hw : Smooth w) (hs : HasCompactSupport w)
    (hu : Smooth u) (hv : Smooth v) {s t : ℝ}
    (hLu : ∀ x, lap u x = (s ^ 2 - 1) * u x) (hLv : ∀ x, lap v x = (t ^ 2 - 1) * v x) :
    Integrable (fun y => u y * applyGrad w v y - applyGrad w u y * v y) ∧
    (s ^ 2 - t ^ 2) * (∫ y, w y * (u y * v y)) =
      ∫ y, u y * applyGrad w v y - applyGrad w u y * v y := by
  have hi (j : Fin n) : Integrable (fun y => pd j w y * bracket u v j y) :=
    compact_mul (hs.fderiv_apply ℝ (EuclideanSpace.single j 1)) (pd_smooth hw j).continuous
      (bracket_smooth hu hv j).continuous
  have hi' (j : Fin n) : Integrable (fun y => w y * pd j (bracket u v j) y) :=
    compact_mul hs hw.continuous (pd_smooth (bracket_smooth hu hv j) j).continuous
  have he : (fun y => u y * applyGrad w v y - applyGrad w u y * v y) =
      fun y => ∑ j, pd j w y * bracket u v j y := by
    ext y
    unfold applyGrad bracket
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  simp_rw [pd_parts hs hw (bracket_smooth hu hv _)]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hi' j),
    ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [bracket_deriv hu hv]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change _ = -(w x * (u x * lap v x - lap u x * v x))
  rw [hLu, hLv]
  ring

end Transverse
end Drum
end
