-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseBase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

theorem sq_cont (hv : v ∈ testFunctions U) (i : Fin d) : Continuous (sq i v) :=
  (grad_cont hv).sub ((pd_cont hv i).pow 2)

theorem sqrt_int {f : Euc d → ℝ} (hU : IsFiniteVolOpen U)
    (hc : Continuous f) (hi : Integrable f) (hf : ∀ x, 0 ≤ f x) :
    IntegrableOn (fun x => √(f x)) U := by
  have h1 : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  apply Integrable.mono' (h1.add hi.integrableOn) hc.sqrt.aestronglyMeasurable
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (√(f x) - 1), Real.sq_sqrt (hf x)]

theorem variation_int (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) (i : Fin d) :
    IntegrableOn (variation i v) U :=
  sqrt_int hU (sq_cont (W_test hv) i) (sq_int (W_test hv) i) (sq_nonnegative _ _)

theorem coarse_int (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) :
    IntegrableOn (countVariation v) U := by
  have hi := sqrt_int hU (grad_cont hv) (grad_int hv) (grad_nonneg v)
  have hc : Continuous (countVariation v) := by
    have h := hv.1.continuous
    have hg := grad_cont hv
    unfold countVariation; fun_prop
  apply Integrable.mono' ((hi.const_mul (2 * (π / 2))).const_mul (countVariationFactor d))
    hc.aestronglyMeasurable
  filter_upwards with x
  have hp := factor_nonneg d
  unfold countVariation
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (by positivity)) hp

theorem bulk_int (hv : v ∈ testFunctions U) : Integrable (countBulk v) := by
  have hw := W_test hv
  exact (hw.1.continuous.integrable_of_hasCompactSupport hw.2.1).sub
    ((grad_int hv).const_mul ((d : ℝ) * (π / 2) ^ 2))

theorem integral_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : 0 ≤ᵐ[μ] f) (hgn : 0 ≤ᵐ[μ] g) :
    (∫ x, f x * g x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hfn hgn
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h


theorem integral_variation (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) (i : Fin d) :
    (∫ x in U, variation i v x) ≤
      2 * c ^ 2 * (√(error U v) * √(energy v - mass (pd i v))) := by
  let f := fun x => |1 - v x|
  let g := fun x => √(sq i v x)
  have he : (fun x => f x ^ 2) = (fun x => (1 - v x) ^ 2) := by ext; exact sq_abs _
  have he' : (fun x => g x ^ 2) = sq i v := by ext; exact Real.sq_sqrt (sq_nonnegative _ _ _)
  have hf : MemLp f 2 (volume.restrict U) := by
    refine (memLp_two_iff_integrable_sq
      ((continuous_const.sub hv.1.continuous).abs.aestronglyMeasurable)).2 ?_
    change Integrable (fun x => f x ^ 2) (volume.restrict U)
    rw [he]; exact error_int hU hv
  have hg : MemLp g 2 (volume.restrict U) := by
    refine (memLp_two_iff_integrable_sq (sq_cont hv i).sqrt.aestronglyMeasurable).2 ?_
    rw [he']; exact (sq_int hv i).integrableOn
  have hi : IntegrableOn (fun x => f x * g x) U := hf.integrable_mul hg
  have hh := integral_cauchy hf hg (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  rw [he, he'] at hh
  have hq := setIntegral_le_integral (s := U) (sq_int hv i) (Eventually.of_forall (sq_nonnegative i v))
  rw [sq_total hv] at hq
  refine (integral_mono (variation_int hU hv i) (hi.const_mul (2 * c ^ 2))
    (fun x => variation_bound hv i x)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq)
    (Real.sqrt_nonneg _))) (by positivity)

theorem integral_bulk (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) :
    vol U - c ^ 2 * (error U v + d * energy v) ≤ ∫ x in U, countBulk v x := by
  have hc : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  have hw := W_test hv
  have hi : IntegrableOn (W v) U :=
    (hw.1.continuous.integrable_of_hasCompactSupport hw.2.1).integrableOn
  have hg := grad_int hv
  have hx : (∫ x in U, 1 - W v x) ≤ ∫ x in U, c ^ 2 * (1 - v x) ^ 2 := by
    refine integral_mono (hc.sub hi) ((error_int hU hv).const_mul _) ?_
    intro x
    have he := pow_le_pow_left₀ (abs_nonneg _) (cos_bound (v x)) 2
    rw [sq_abs, mul_pow, sq_abs] at he
    change 1 - sin (c * v x) ^ 2 ≤ _
    linarith only [he, Real.sin_sq_add_cos_sq (c * v x)]
  have he : (∫ x in U, gradSq v x) ≤ energy v :=
    setIntegral_le_integral hg (Eventually.of_forall (grad_nonneg v))
  rw [integral_sub hc hi, integral_const_mul,
    show (∫ _x in U, (1 : ℝ)) = vol U by simp [vol, Measure.real]] at hx
  change _ ≤ ∫ x in U, W v x - (d : ℝ) * c ^ 2 * gradSq v x
  rw [integral_sub hi (hg.integrableOn.const_mul _), integral_const_mul, error]
  linarith only [hx, mul_le_mul_of_nonneg_left he (show 0 ≤ (d : ℝ) * c ^ 2 by positivity)]

theorem coarse_bound (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) (i : Fin d) :
    countVariationFactor d * (∫ x in U, variation i v x) ≤ ∫ x in U, countVariation v x := by
  rw [← integral_const_mul]
  exact integral_mono ((variation_int hU hv i).const_mul _) (coarse_int hU hv)
    (fun x => mul_le_mul_of_nonneg_left (variation_le hv i x) (factor_nonneg d))

end Transverse

theorem countFourier_of_transverse (hf : TransverseFourierInput) : CountFourierInput := by
  intro d hd U hU v hv
  refine ⟨Transverse.grad_int hv, (Transverse.bulk_int hv).integrableOn, Transverse.coarse_int hU hv, ?_⟩
  intro ε hε
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨m, A, -, hA, ht, he⟩ := hf hd hU v hv i ε hε
  have hw := weylConst_pos le_rfl d
  exact ⟨m, A, hA, ht, he.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (Transverse.coarse_bound hU hv i) (by positivity)) _)⟩
end Drum
end
