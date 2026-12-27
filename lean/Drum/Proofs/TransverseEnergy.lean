-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseAction

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {a b : Euc d → ℝ}

def C1 (v : Euc d → ℝ) := ContDiff ℝ 1 v

theorem pd_c1 (h : C1 v) (j : Fin d) : Continuous (pd j v) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
    ((show ContDiff ℝ 1 v from h).continuous_fderiv (by simp))

theorem c1_parts (ha : ContDiff ℝ 1 a) (hs : HasCompactSupport a)
    (hb : ContDiff ℝ 1 b) (i : Fin d) :
    (∫ y, pd i a y * b y) = -(∫ y, a y * pd i b y) := by
  have hp : HasCompactSupport (pd i a) := hs.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a) (g := b) (v := EuclideanSpace.single i 1)
    (compact_mul hp (pd_c1 ha i) hb.continuous)
    (compact_mul hs ha.continuous (pd_c1 hb i))
    (compact_mul hs ha.continuous hb.continuous)
    (fun x _ => ha.differentiable_one x) (fun x _ => hb.differentiable_one x)
  change (∫ x, a x * pd i b x) = -(∫ x, pd i a x * b x) at h
  rw [h, neg_neg]

def cut (v : Euc d → ℝ) (x : Euc d) := sin (c * v x)

theorem cut_smooth (hv : v ∈ testFunctions U) : Smooth (cut v) :=
  (contDiff_const.mul hv.1).sin

theorem cut_compact (hv : v ∈ testFunctions U) : HasCompactSupport (cut v) :=
  hv.2.1.comp_left (g := fun z => sin (c * z)) (by simp)

theorem cut_pd (hv : v ∈ testFunctions U) (j : Fin d) (x : Euc d) :
    pd j (cut v) x = cos (c * v x) * c * pd j v x := by
  have he := ((hv.1.differentiable (by simp) x).hasFDerivAt.const_mul c).sin
  unfold pd cut
  rw [he.fderiv]
  simp [smul_eq_mul, mul_assoc]

theorem cut_sq (hv : v ∈ testFunctions U) (j : Fin d) (x : Euc d) :
    pd j (cut v) x ^ 2 ≤ c ^ 2 * pd j v x ^ 2 := by
  rw [cut_pd hv, mul_assoc, mul_pow, mul_pow]
  apply mul_le_of_le_one_left (by positivity)
  nlinarith only [Real.sin_sq_add_cos_sq (c * v x), sq_nonneg (sin (c * v x))]

theorem mul_compact {u : Euc d → ℝ} (h : HasCompactSupport u) (b : Euc d → ℝ) :
    HasCompactSupport (fun x => u x * b x) :=
  HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport u) from h)
    (fun x hx => subset_tsupport u (fun he => hx (by simp [show u x = 0 from he])))

def squareEnergy (v b : Euc d → ℝ) (i : Fin d) (x : Euc d) := (c * pd i v x * b x) ^ 2
def term (v b : Euc d → ℝ) (i : Fin d) (x : Euc d) :=
  W v x * b x * pd i (pd i b) x

theorem square_int (hv : v ∈ testFunctions U) (hb : ContDiff ℝ 1 b) (i : Fin d) :
    Integrable (squareEnergy v b i) := by
  have hp : HasCompactSupport (pd i v) := hv.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hc := pd_cont hv i
  have hs := hb.continuous
  have hi := mul_compact hp (fun x => c * b x)
  have he : (fun x => c * pd i v x * b x) = (fun x => pd i v x * (c * b x)) := by ext; ring
  rw [← he] at hi
  exact (by unfold squareEnergy; fun_prop : Continuous (squareEnergy v b i)).integrable_of_hasCompactSupport
    (hi.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))

theorem mixed_int (hv : v ∈ testFunctions U) (hb : ContDiff ℝ 1 b) (i : Fin d)
    (hb' : ContDiff ℝ 1 (pd i b)) : Integrable (term v b i) :=
  compact_mul (mul_compact (W_test hv).2.1 b) ((W_test hv).1.continuous.mul hb.continuous)
    (pd_c1 hb' i)

theorem cross_energy (hv : v ∈ testFunctions U) (hb : ContDiff ℝ 1 b) (i : Fin d)
    (hb' : ContDiff ℝ 1 (pd i b)) :
    mass (pd i (fun x => cut v x * b x)) ≤
      (∫ x, squareEnergy v b i x) - ∫ x, term v b i x := by
  let a := fun x => W v x * b x
  have ha : ContDiff ℝ 1 a := ((W_test hv).1.of_le (by simp)).mul hb
  have hs : HasCompactSupport a := mul_compact (W_test hv).2.1 _
  have hi : Integrable (fun x => pd i a x * pd i b x) :=
    compact_mul (hs.fderiv_apply ℝ (EuclideanSpace.single i 1)) (pd_c1 ha i) hb'.continuous
  have h1 : ContDiff ℝ 1 (fun x => cut v x * b x) := ((cut_smooth hv).of_le (by simp)).mul hb
  have h2 : HasCompactSupport (fun x => cut v x * b x) := mul_compact (cut_compact hv) b
  have h3 := h2.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have h4 : Integrable (fun x => pd i (fun x => cut v x * b x) x ^ 2) :=
    (show Continuous (fun x => pd i (fun x => cut v x * b x) x ^ 2) from (pd_c1 h1 i).pow 2).integrable_of_hasCompactSupport
      (h3.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have he := c1_parts ha hs hb' i
  change _ ≤ _ - ∫ x, a x * pd i (pd i b) x
  rw [sub_eq_add_neg, ← he, ← integral_add (square_int hv hb i) hi]
  apply integral_mono h4 ((square_int hv hb i).add hi)
  intro x
  simp only [Pi.add_apply, squareEnergy, a]
  rw [pd_mul i ((cut_smooth hv).differentiable (by simp)) hb.differentiable_one,
    pd_mul i ((W_test hv).1.differentiable (by simp)) hb.differentiable_one, pd_W hv]
  have hx := mul_le_mul_of_nonneg_right (cut_sq hv i x) (sq_nonneg (b x))
  rw [cut_pd hv] at hx ⊢
  unfold cut W
  linarith only [hx]

end Transverse
end Drum
end
