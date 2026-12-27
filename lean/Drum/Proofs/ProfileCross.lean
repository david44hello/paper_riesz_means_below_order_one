-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileOrientation

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Signed steps and the exact mass of each phase of a Gaussian crossing. -/

def sign (b : Bool) : ℝ := if b then 1 else -1

def disp (b : Bool) (z : Euc d) := sign b • z

def step (b : Bool) (U : Set (Euc d)) (z x : Euc d) :=
  max (sign b * (ind U x - ind U (x - disp b z))) 0

def side (b : Bool) (U : Set (Euc d)) := if b then U else Uᶜ

def factor (b : Bool) (a : ℝ) := if b then 1 - a else a

def weight (b : Bool) (U : Set (Euc d)) (x : Euc d) :=
  ind (side b U) x * factor b (gaussianAverage U 1 x)

theorem step_nn (b : Bool) (U : Set (Euc d)) (z x : Euc d) : 0 ≤ step b U z x :=
  le_max_right _ _

theorem step_in (U : Set (Euc d)) (z x : Euc d) :
    step true U z x = ind U x * (1 - ind U (x-z)) := by
  simp only [step,disp,sign,ite_true,one_smul,one_mul]
  rcases ind_cases U x with hx|hx <;> rcases ind_cases U (x-z) with h|h <;> norm_num [h,hx]

theorem step_out (U : Set (Euc d)) (z x : Euc d) :
    step false U z x = step true U z (x+z) := by
  simp [step,disp,sign,sub_eq_add_neg]

theorem step_le (b : Bool) (U : Set (Euc d)) (z x : Euc d) : |step b U z x| ≤ 1 := by
  have h (y : Euc d) : |step true U z y| ≤ 1 := by
    rw [abs_of_nonneg (step_nn _ _ _ _), step_in]
    exact (mul_le_of_le_one_right (ind_mem _ _).1 (sub_le_self _ (ind_mem _ _).1)).trans
      (ind_mem _ _).2
  cases b
  · rw [step_out]; exact h _
  · exact h _

theorem step_meas {U : Set (Euc d)} (ho : IsOpen U) (b : Bool) :
    Measurable (Function.uncurry (step b U)) := by
  have hm := ind_meas ho
  unfold Function.uncurry step disp
  fun_prop

variable {U : Set (Euc d)}

theorem step_in_int (hU : IsFiniteVolOpen U) (z : Euc d) :
    Integrable (step true U z) ∧
    (∫ x, step true U z x) = vol U - overlap U (ind U) z := by
  have he : step true U z = U.indicator (fun x => 1 - ind U (x-z)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [step_in,ind,hx]
  have hi : IntegrableOn (fun _ : Euc d => (1:ℝ)) U := integrableOn_const hU.2.2.ne
  have hj := ((ind_int hU).comp_sub_right z).integrableOn (s := U)
  rw [he,integral_indicator hU.1.measurableSet,integral_sub hi hj]
  exact ⟨(hi.sub hj).integrable_indicator hU.1.measurableSet,
    by simp [vol,Measure.real,overlap]⟩

theorem step_int (hU : IsFiniteVolOpen U) (b : Bool) (z : Euc d) :
    Integrable (step b U z) ∧
    (∫ x, step b U z x) = shiftGap U z / 2 := by
  obtain ⟨hi,h⟩ := step_in_int hU z
  rw [gap_overlap hU]
  cases b
  · have he : step false U z = fun x => step true U z (x+z) := funext (step_out _ _)
    rw [he, integral_add_right_eq_self, h]
    exact ⟨hi.comp_add_right _, by ring⟩
  · exact ⟨hi, by rw [h]; ring⟩

theorem prod_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hn : ∀ a b, 0 ≤ f a b)
    (hi : ∀ a, Integrable (f a) ν)
    (hj : Integrable (fun a => ∫ b, f a b ∂ν) μ) :
    Integrable (Function.uncurry f) (μ.prod ν) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hi, ?_⟩
  simpa only [Function.uncurry,Real.norm_eq_abs,fun a b => abs_of_nonneg (hn a b)] using hj

theorem G_step_int (hp : Projections d) (hU : IsFiniteVolOpen U) (b : Bool) :
    Integrable (Function.uncurry (fun z x => G z * step b U z x)) (volume.prod volume) := by
  refine prod_nonneg ((G_cont.measurable.comp measurable_fst).mul (step_meas hU.1 b))
    (fun z x => mul_nonneg (G_pos _).le (step_nn _ _ _ _))
    (fun z => (step_int hU b z).1.const_mul _) ?_
  have hj := (weighted_overlap hp.1 hU (ind_meas hU.1)
    (fun x => by rw [abs_of_nonneg (ind_mem U x).1]; exact (ind_mem U x).2)).1
  have he (z : Euc d) : (∫ x, G z * step b U z x) =
      G z * vol U - G z * overlap U (ind U) z := by
    rw [integral_const_mul, (step_int hU b z).2,gap_overlap hU]
    ring
  simp_rw [he]
  exact (hp.1.mul_const _).sub hj

theorem step_weight (hp : Projections d) (ho : IsOpen U) (b : Bool) (x : Euc d) :
    (∫ z, G z * step b U z x) = weight b U x := by
  have hi : Integrable (fun z => G z * ind U (x+z)) :=
    integrable_factor hp.1 ((ind_meas ho).comp ((measurable_const (a := x)).add measurable_id))
    (fun z => by rcases ind_cases U (x+z) with hx|hx <;> simp [hx])
  cases b
  · have he (z : Euc d) : G z * step false U z x = G z * ind U (x+z) * ind Uᶜ x := by
      rw [step_out,step_in,add_sub_cancel_right]
      by_cases hx : x ∈ U <;> simp [ind,hx]
    simp_rw [he]
    rw [integral_mul_const]
    simp [weight,side,factor,avg_as_shift U ho,mul_comm]
  · rw [← integral_neg_eq_self]
    have he (z : Euc d) : G (-z) * step true U (-z) x =
        ind U x * (G z - G z * ind U (x+z)) := by
      rw [G_even,step_in,sub_neg_eq_add]; ring
    simp_rw [he]
    rw [integral_const_mul,integral_sub hp.1 hi,hp.2.2.1]
    simp [weight,side,factor,avg_as_shift U ho]

theorem weight_int (hp : Projections d) (hU : IsFiniteVolOpen U) (b : Bool) :
    Integrable (weight b U) ∧
    (∫ x, weight b U x) = (∫ z, G z * shiftGap U z) / 2 := by
  have h := G_step_int hp hU b
  have he : weight b U = (fun x => ∫ z, G z * step b U z x) :=
    funext fun x => (step_weight hp hU.1 b x).symm
  rw [he]
  refine ⟨h.integral_prod_right,?_⟩
  rw [← integral_integral_swap h]
  simp_rw [integral_const_mul, fun z => (step_int hU b z).2, ← mul_div_assoc, integral_div]

theorem weight_limit (hr : Radial d) (hp : Projections d) {V : ℕ → Set (Euc d)}
    (hU : ∀ i, IsFiniteVolOpen (V i)) (hf : Flat V) (b : Bool) :
    Limit (scale V) (fun i => ∫ x, weight b (V i) x) (phi 0) := by
  have h := (hr V hU hf).1.div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  unfold Limit
  simp_rw [fun i => (weight_int hp (hU i) b).2, div_right_comm _ 2 (scale V _)]
  exact h

end Profile
end Drum
end
