-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

def c : ℝ := π / 2
def W (v : Euc d → ℝ) (x : Euc d) := sin (c * v x) ^ 2
def sq (i : Fin d) (v : Euc d → ℝ) (x : Euc d) := gradSq v x - (pd i v x) ^ 2
def variation (i : Fin d) (v : Euc d → ℝ) (x : Euc d) := √(sq i (W v) x)
def error (U : Set (Euc d)) (v : Euc d → ℝ) := ∫ x in U, (1 - v x) ^ 2
def normalizer (d : ℕ) := max 1 ((d : ℝ) - 1)

end Transverse

/-- A simultaneous Fourier approximation at any prescribed coordinate axis.
The commutator term retains the L¹ norm of the transverse gradient of
W = sin²(π v/2). The coefficient vanishes when the transverse dimension is zero. -/
def TransverseFourierInput : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ v ∈ testFunctions U, ∀ i : Fin d, ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (A : CountSlice d m), A.axis = i ∧ A.Good v ∧
        π * weylConst 0 d * (∫ x in U, countBulk v x) ≤
          (∫ t in (0 : ℝ)..A.b, A.signal t) + ε ∧
        (∫ t in (0 : ℝ)..A.b, negativeTrace (A.H t)) ≤
          π * weylConst 0 d * (countVariationFactor d * ∫ x in U, Transverse.variation i v x) + ε

namespace Transverse

variable {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem c_pos : 0 < c := by unfold c; positivity

theorem normalizer_pos (d : ℕ) : 0 < normalizer d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem factor_nonneg (d : ℕ) : 0 ≤ countVariationFactor d := by
  unfold countVariationFactor; split <;> positivity

theorem factor_le (hd : 1 ≤ d) :
    countVariationFactor d ≤ 3 / 4 * ((d : ℝ) / √(normalizer d)) := by
  have hp : √(√(π ^ 2 / 32)) ≤ 3 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_d4]
  by_cases he : d = 1
  · rw [countVariationFactor, ite_eq_left he]
    positivity
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  rw [countVariationFactor, ite_eq_right he, normalizer, max_eq_right (by linarith), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem pd_cont (hv : v ∈ testFunctions U) (i : Fin d) : Continuous (pd i v) :=
  (show ContDiff ℝ (∞ : WithTop ℕ∞) (pd i v) from
    (hv.1.fderiv_right (by simp)).clm_apply contDiff_const).continuous

theorem pd_int (hv : v ∈ testFunctions U) (i : Fin d) : Integrable (fun x => pd i v x ^ 2) := by
  have hs : HasCompactSupport (pd i v) :=
    hv.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact (show Continuous (fun x => pd i v x ^ 2) from (pd_cont hv i).pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

theorem grad_int (hv : v ∈ testFunctions U) : Integrable (gradSq v) :=
  integrable_finsetSum _ fun i _ => pd_int hv i

theorem grad_cont (hv : v ∈ testFunctions U) : Continuous (gradSq v) :=
  continuous_finsetSum _ (fun i _ => (pd_cont hv i).pow 2)

theorem grad_nonneg (v : Euc d → ℝ) (x : Euc d) : 0 ≤ gradSq v x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_nonnegative (i : Fin d) (v : Euc d → ℝ) (x : Euc d) : 0 ≤ sq i v x := by
  exact sub_nonneg.mpr (Finset.single_le_sum (f := fun j => pd j v x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem sq_le (i : Fin d) (v : Euc d → ℝ) (x : Euc d) : sq i v x ≤ gradSq v x :=
  sub_le_self _ (sq_nonneg _)

theorem sq_int (hv : v ∈ testFunctions U) (i : Fin d) : Integrable (sq i v) :=
  (grad_int hv).sub (pd_int hv i)

theorem sq_total (hv : v ∈ testFunctions U) (i : Fin d) :
    (∫ x, sq i v x) = energy v - mass (pd i v) := by
  exact integral_sub (grad_int hv) (pd_int hv i)

theorem transverse_nonneg (hv : v ∈ testFunctions U) (i : Fin d) : 0 ≤ energy v - mass (pd i v) :=
  (sq_total hv i) ▸ integral_nonneg (sq_nonnegative i v)

theorem sq_one (v : Euc 1 → ℝ) (i : Fin 1) (x : Euc 1) : sq i v x = 0 := by
  have : i = 0 := Subsingleton.elim _ _
  simp [this, sq, gradSq]

theorem error_int (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) :
    IntegrableOn (fun x => (1 - v x) ^ 2) U := by
  have hc : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  have hi : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have hs : Integrable (fun x => v x ^ 2) :=
    (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  simp_rw [sub_sq, one_pow, mul_one]
  exact (hc.sub (hi.integrableOn.const_mul _)).add hs.integrableOn

theorem W_test (hv : v ∈ testFunctions U) : W v ∈ testFunctions U := by
  have hh : tsupport (W v) ⊆ tsupport v := by
    apply closure_mono
    intro x hx
    change W v x ≠ 0 at hx
    exact fun he => hx (by simp [W, show v x = 0 from he])
  have hk : IsCompact (tsupport v) := hv.2.1
  exact ⟨(contDiff_const.mul hv.1).sin.pow 2,
    hk.of_isClosed_subset (isClosed_tsupport _) hh, hh.trans hv.2.2⟩

theorem pd_W (hv : v ∈ testFunctions U) (i : Fin d) (x : Euc d) :
    pd i (W v) x = 2 * c * sin (c * v x) * cos (c * v x) * pd i v x := by
  have h := ((hv.1.differentiable (by simp) x).hasFDerivAt.const_mul c).sin.pow 2
  unfold pd W
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

theorem variation_eq (hv : v ∈ testFunctions U) (i : Fin d) (x : Euc d) :
    variation i v x = 2 * c * |sin (c * v x)| * |cos (c * v x)| * √(sq i v x) := by
  have hc := c_pos
  have he : sq i (W v) x =
      (2 * c * sin (c * v x) * cos (c * v x)) ^ 2 * sq i v x := by
    unfold sq gradSq
    simp_rw [pd_W hv, mul_pow]
    rw [mul_sub, Finset.mul_sum]
  rw [variation, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_mul, abs_mul, abs_of_pos (show 0 < 2 * c by positivity)]

theorem variation_le (hv : v ∈ testFunctions U) (i : Fin d) (x : Euc d) :
    variation i v x ≤ 2 * c * |cos (c * v x)| * √(gradSq v x) := by
  have hc := c_pos
  rw [variation_eq hv]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (abs_nonneg _))
    (Real.sqrt_le_sqrt (sq_le i v x)) (by positivity) (by positivity)

theorem cos_bound (s : ℝ) : |cos (c * s)| ≤ c * |1 - s| := by
  rw [← Real.sin_pi_div_two_sub]
  refine Real.abs_sin_le_abs.trans_eq ?_
  rw [show π / 2 - c * s = c * (1 - s) by unfold c; ring, abs_mul, abs_of_pos c_pos]

theorem variation_bound (hv : v ∈ testFunctions U) (i : Fin d) (x : Euc d) :
    variation i v x ≤ 2 * c ^ 2 * (|1 - v x| * √(sq i v x)) := by
  have hc := c_pos
  rw [variation_eq hv]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * c)
      (Real.abs_sin_le_one (c * v x))) (cos_bound (v x)) (abs_nonneg _) (by positivity))
      (Real.sqrt_nonneg _)) ?_
  exact le_of_eq (by ring)

end Transverse
end Drum
end
