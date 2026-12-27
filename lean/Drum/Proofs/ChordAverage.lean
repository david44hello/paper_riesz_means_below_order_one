-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount
public import Drum.Proofs.ChordAverageLine

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace ChordAverage
variable {n : ℕ}

def fiber (m : Part) (x : ℝ) (z : Euc n) (t : ℝ) :=
  kernel m (EuclideanSpace.single 0 x) (join (t,z))

theorem fiber_eq (m : Part) (x : ℝ) (z : Euc n) (t : ℝ) :
    fiber m x z t = value m (1 - (t ^ 2 + ‖z‖ ^ 2)) (1 - ((t + x) ^ 2 + ‖z‖ ^ 2)) := by
  rw [fiber,kernel,join_add,join_norm,join_norm]

theorem missed (m : Part) (x : ℝ) {z : Euc n} (hz : z ∉ base n) : fiber m x z = 0 := by
  ext t
  have h1 := le_of_not_gt (mt base_mem.mpr hz)
  rw [fiber_eq]
  exact value_zero m (by nlinarith [sq_nonneg t]) (by nlinarith [sq_nonneg (t+x)])

theorem scaled (m : Part) (x : ℝ) {z : Euc n} (hz : z ∈ base n) (t : ℝ) :
    fiber m x z (h z * t) = h z * kernel m (x / h z) t := by
  have h0 := hpos hz
  have heq (u : ℝ) : 1 - ((h z * u) ^ 2 + ‖z‖ ^ 2) = h z ^ 2 * (1 - u ^ 2) := by
    rw [mul_pow,hsq hz]
    ring
  rw [fiber_eq,show h z * t + x = h z * (t + x / h z) by field_simp,
    heq,heq,value_scale _ _ _ _ h0]
  simp [kernel]

theorem fiber_int (m : Part) (x : ℝ) (z : Euc n) : Integrable (fiber m x z) := by
  by_cases hz : z ∈ base n
  · rw [← integrable_comp_mul_left_iff (fiber m x z) (hpos hz).ne']
    simp_rw [scaled m x hz]
    exact (line_integrable _ _).const_mul _
  rw [missed m x hz]
  simp

theorem fiber_integral (m : Part) (x : ℝ) (z : Euc n) :
    (∫ t, fiber m x z t) = h z ^ 2 * total m (x / h z) := by
  by_cases hz : z ∈ base n
  · have h0 := hpos hz
    have he := Measure.integral_comp_mul_left (fiber m x z) (h z)
    simp_rw [scaled m x hz] at he
    rw [integral_const_mul,abs_of_pos (inv_pos.mpr h0),smul_eq_mul] at he
    unfold total
    field_simp at he
    linarith
  rw [missed m x hz,hzero hz]
  simp

theorem weighted_meas (m : Part) (x : ℝ) :
    Measurable (fun z : Euc n => h z ^ 2 * total m (x / h z)) :=
  (hcont.pow 2).measurable.mul ((total_meas m).comp (measurable_const.div hcont.measurable))

theorem weighted_int (m : Part) (x : ℝ) (n : ℕ) :
    Integrable (fun z : Euc n => h z ^ 2 * total m (x / h z)) := by
  have hi : Integrable ((base n).indicator (fun _ => bound)) := by
    rw [integrable_indicator_iff (base_meas n)]
    exact integrableOn_const (base_fin n)
  apply hi.mono' (weighted_meas m x).aestronglyMeasurable
  filter_upwards with z
  have h0 : 0 ≤ h z := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (total_nonneg _ _))]
  by_cases hz : z ∈ base n
  · rw [Set.indicator_of_mem hz]
    exact (mul_le_of_le_one_left (total_nonneg _ _) (by nlinarith [hle z])).trans (total_le m _)
  rw [Set.indicator_of_notMem hz,hzero hz,zero_pow (by decide : 2 ≠ 0),zero_mul]

theorem split_integrable (m : Part) (x : ℝ) (n : ℕ) :
    Integrable (fun p : ℝ × Euc n => kernel m (EuclideanSpace.single 0 x) (join p))
      (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × Euc n => kernel m (EuclideanSpace.single 0 x) (join p)) :=
    (kernel_meas_at m _).comp join_preserving.measurable
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fiber_int m x), ?_⟩
  apply (weighted_int m x n).congr
  filter_upwards with z
  rw [← fiber_integral m x z]
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _ _)]
  rfl

theorem disintegrate (m : Part) (x : ℝ) (n : ℕ) :
    total m (EuclideanSpace.single (0 : Fin (n+1)) x) =
      ∫ z in base n, h z ^ 2 * total m (x / h z) := by
  let f := kernel m (EuclideanSpace.single (0 : Fin (n+1)) x)
  have hi := split_integrable m x n
  change (∫ p, f p) = _
  rw [← join_preserving.integral_comp join_embedding f]
  change (∫ p : ℝ × Euc n, f (join p) ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi]
  change (∫ z : Euc n, ∫ t, fiber m x z t) = _
  simp_rw [fiber_integral]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [hzero hz, zero_pow (by decide : 2 ≠ 0),zero_mul]

theorem denominator (n : ℕ) :
    (∫ p : Euc (n+1), √(1 - ‖p‖ ^ 2)) = mass n * (π / 2) := by
  have hi := disintegrate .mass 0 n
  simp_rw [total_mass,semicircle] at hi
  rw [hi,integral_mul_const]
  rfl


theorem weight_expansion (x : ℝ) (n : ℕ) :
    (fun z : Euc n => h z ^ 2 * ceW (x / h z)) =
      fun z => 3 * (h z ^ 2 * total .inside (x / h z)) +
        9 * π / 8 * (h z ^ 2 * total .outside (x / h z)) := by
  ext z
  rw [total_inside,total_outside,ceW]
  ring

theorem weight_int (x : ℝ) (n : ℕ) :
    IntegrableOn (fun z : Euc n => h z ^ 2 * ceW (x / h z)) (base n) := by
  rw [weight_expansion]
  exact (((weighted_int .inside x n).const_mul 3).add
    ((weighted_int .outside x n).const_mul (9 * π / 8))).integrableOn

theorem numerator (n : ℕ) (x : ℝ) :
    ceW (EuclideanSpace.single (0 : Fin (n+1)) x) =
      ∫ z in base n, h z ^ 2 * ceW (x / h z) := by
  rw [weight_expansion,integral_add
      ((weighted_int .inside x n).const_mul 3).integrableOn
      ((weighted_int .outside x n).const_mul (9 * π / 8)).integrableOn,
    integral_const_mul,integral_const_mul,← disintegrate,← disintegrate,
    total_inside,total_outside]
  rfl

theorem factor_cancel (x : ℝ) (z : Euc n) :
    √(factor n) * x * coord z = x / h z := by
  have hp := Real.sqrt_pos.mpr (factor_pos n)
  unfold coord
  rw [mul_inv_rev,div_eq_mul_inv]
  field_simp

theorem average (n : ℕ) (x : ℝ) :
    Integrable (fun y => ceW (√(factor n) * x * y)) (distribution n) ∧
    ceWeight (n+2) x * (π / 2) =
      ∫ y, ceW (√(factor n) * x * y) ∂distribution n := by
  have hg : Measurable (fun y => ceW (√(factor n) * x * y)) :=
    ceW_meas.comp (measurable_const.mul measurable_id)
  constructor
  · apply distribution_integrable hg
    simp_rw [factor_cancel]
    exact weight_int _ _
  rw [distribution_integral n _ hg]
  simp_rw [factor_cancel]
  have heq : ceWeight (n+2) x =
      ceW (EuclideanSpace.single (0 : Fin (n+1)) x) /
        (∫ p : Euc (n+1), √(1 - ‖p‖ ^ 2)) := by
    unfold ceWeight
    simp only [dite_eq_left (show 0 < n + 2 - 1 by omega)]
    rfl
  rw [heq,denominator,← numerator]
  have hp := mass_pos n
  field_simp

end ChordAverage

open ChordAverage in
/-- Section 5 chord averaging, including the single chord with zero-dimensional base. -/
theorem countChord_proof : CountChordInput := by
  intro d hd
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2,by omega⟩
  refine ⟨distribution n,distribution_prob n,distribution_nonneg n,
    (second_moment n).1,(second_moment n).2,?_⟩
  intro x _
  simpa only [Nat.cast_add,Nat.cast_ofNat,factor] using average n x


end Drum
end
