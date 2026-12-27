-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfilePlane

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! A2 orientation. A bounded first-moment shortfall is exactly a
weighted discrepancy from the signed tangent half-space. -/

def field (U : Set (Euc d)) (y n : Euc d) : ℝ :=
  ∫ z, G z * ⟪z,n⟫ * ind U (y+z)

def flaw (U : Set (Euc d)) (y n : Euc d) := phi 0 - field U y n

def mismatch (U : Set (Euc d)) (y n z : Euc d) := |ind U (y+z) - plane n z|

variable {n : Euc d} {U : Set (Euc d)}

theorem mismatch_nonneg (U : Set (Euc d)) (y n z : Euc d) :
    0 ≤ mismatch U y n z := abs_nonneg _

theorem mismatch_le (U : Set (Euc d)) (y n z : Euc d) :
    mismatch U y n z ≤ 1 := by
  unfold mismatch
  rcases ind_cases U (y+z) with h|h <;> rcases plane_cases n z with h'|h' <;> simp [h,h']

theorem mismatch_meas (ho : IsOpen U) (y n : Euc d) : Measurable (mismatch U y n) :=
  (show Continuous (fun x : ℝ => |x|) by fun_prop).measurable.comp
    (((ind_meas ho).comp ((measurable_const (a := y)).add measurable_id)).sub
    (plane_meas n))

theorem integrable_factor {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hi : Integrable f μ) (hm : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    Integrable (fun z => f z * g z) μ := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb z)

theorem field_int (hp : Projections d) (ho : IsOpen U) (hn : ‖n‖ = 1) (y : Euc d) :
    Integrable (fun z => G z * ⟪z,n⟫ * ind U (y+z)) :=
  integrable_factor (moment_int hp hn) ((ind_meas ho).comp (measurable_const.add measurable_id))
    (fun z => by rcases ind_cases U (y+z) with h|h <;> simp [h])

theorem flaw_identity (U : Set (Euc d)) (y n z : Euc d) :
    G z * |⟪z,n⟫| * mismatch U y n z =
      G z * max ⟪z,n⟫ 0 - G z * ⟪z,n⟫ * ind U (y+z) := by
  unfold mismatch plane
  by_cases h : 0 < ⟪z,n⟫
  · rw [ite_eq_left h,abs_of_pos h,max_eq_left h.le]
    rcases ind_cases U (y+z) with e|e <;> simp [e]
  · rw [ite_eq_right h,abs_of_nonpos (not_lt.mp h),max_eq_right (not_lt.mp h)]
    rcases ind_cases U (y+z) with e|e <;> simp [e]

theorem flaw_integral (hp : Projections d) (ho : IsOpen U) (hn : ‖n‖ = 1) (y : Euc d) :
    Integrable (fun z => G z * |⟪z,n⟫| * mismatch U y n z) ∧
      (∫ z, G z * |⟪z,n⟫| * mismatch U y n z) = flaw U y n := by
  obtain ⟨hi,h⟩ := positive_part hp hn
  have hj := field_int hp ho hn y
  simp_rw [flaw_identity]
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,h]; rfl⟩

theorem flaw_nonneg (hp : Projections d) (ho : IsOpen U) (hn : ‖n‖ = 1) (y : Euc d) :
    0 ≤ flaw U y n := by
  rw [← (flaw_integral hp ho hn y).2]
  exact integral_nonneg fun z => mul_nonneg (mul_nonneg (G_pos z).le (abs_nonneg _))
    (mismatch_nonneg _ _ _ _)

theorem mismatch_int (hp : Projections d) (ho : IsOpen U) (y n : Euc d) :
    Integrable (fun z => G z * mismatch U y n z) :=
  integrable_factor hp.1 (mismatch_meas ho y n) (fun z => by
    rw [abs_of_nonneg (mismatch_nonneg _ _ _ _)]
    exact mismatch_le _ _ _ _)

theorem mismatch_estimate (hp : Projections d) (ho : IsOpen U) (hn : ‖n‖ = 1)
    (y : Euc d) {a : ℝ} (ha : 0 < a) :
    (∫ z, G z * mismatch U y n z) ≤ 2*a + flaw U y n / a := by
  obtain ⟨hi,h⟩ := thin_strip hp hn ha
  obtain ⟨hj,h'⟩ := flaw_integral hp ho hn y
  refine le_trans ?_ (add_le_add h (le_refl _))
  rw [← h', ← integral_div, ← integral_add hi (hj.div_const a)]
  refine integral_mono (mismatch_int hp ho _ _) (hi.add (hj.div_const a)) ?_
  intro z
  dsimp only
  by_cases hx : ⟪z,n⟫ ∈ Icc (-a) a
  · rw [Set.indicator_of_mem hx,mul_one]
    exact (mul_le_of_le_one_right (G_pos z).le (mismatch_le _ _ _ _)).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg (G_pos _).le (abs_nonneg _))
        (mismatch_nonneg _ _ _ _)) ha.le))
  · rw [Set.indicator_of_notMem hx,mul_zero,zero_add,le_div_iff₀ ha,mul_right_comm]
    have h1 := (lt_of_not_ge (mt abs_le.mp hx)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (G_pos _).le)
      (mismatch_nonneg _ _ _ _)

theorem compare_shift {f : Euc d → ℝ} (hp : Projections d)
    (hm : Measurable f) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (r : Euc d) {a : ℝ} (ha : 0 < a) :
    (∫ z, G (z-r) * f z) ≤
      Real.exp (‖r‖^2)/a * (∫ z, G z * f z) + a := by
  have h (z : Euc d) : |f z| ≤ 1 := by rw [abs_of_nonneg (hf _).1]; exact (hf _).2
  have hi := integrable_factor hp.1 hm h
  have hj := hp.1.comp_sub_right (r+r)
  have hj' : (∫ z, G (z-(r+r))) = 1 := by rw [integral_sub_right_eq_self,hp.2.2.1]
  conv_rhs => rhs; rw [← mul_one a, ← hj']
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono (integrable_factor (hp.1.comp_sub_right r) hm h)
    ((hi.const_mul _).add (hj.const_mul _)) ?_
  intro z
  dsimp only
  refine (mul_le_mul_of_nonneg_right (density_shift_bound z r ha) (hf z).1).trans ?_
  rw [add_mul,mul_assoc _ (G z)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg ha.le (G_pos _).le) (hf _).2)

theorem translated_average (ho : IsOpen U) (y r : Euc d) :
    gaussianAverage U 1 (y+r) = ∫ z, G (z-r) * ind U (y+z) := by
  rw [avg_as_shift U ho, ← integral_add_left_eq_self (fun z => G (z-r) * ind U (y+z)) r]
  simp only [add_sub_cancel_left,add_assoc]

theorem translated_difference (hp : Projections d) (ho : IsOpen U) (hn : ‖n‖ = 1)
    (y r : Euc d) :
    |gaussianAverage U 1 (y+r) - cdf ⟪r,n⟫| ≤ ∫ z, G (z-r) * mismatch U y n z := by
  have hi := integrable_factor (hp.1.comp_sub_right r)
    ((ind_meas ho).comp ((measurable_const (a := y)).add measurable_id))
    (fun z => by rcases ind_cases U (y+z) with h|h <;> simp [h])
  have hj := integrable_factor (hp.1.comp_sub_right r) (plane_meas n) (plane_bound n)
  rw [translated_average ho, ← plane_avg hp hn r, ← integral_sub (f := fun z => G (z-r) *
    ind U (y+z)) hi hj]
  refine abs_integral_le_integral_abs.trans_eq ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [← mul_sub,abs_mul,abs_of_pos (G_pos _),mismatch]

theorem tangent_limit {U : ℕ → Set (Euc d)} (hp : Projections d) (ho : ∀ i, IsOpen (U i))
    {n y : ℕ → Euc d} {e : Euc d} (hn : ∀ i, ‖n i‖ = 1) (ht : Tendsto n atTop (𝓝 e))
    (hf : Tendsto (fun i => flaw (U i) (y i) (n i)) atTop (𝓝 0)) (r : Euc d) :
    Tendsto (fun i => gaussianAverage (U i) 1 (y i+r)) atTop (𝓝 (cdf ⟪r,e⟫)) := by
  have hw : Tendsto (fun i => ∫ z, G z * mismatch (U i) (y i) (n i) z) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (integral_nonneg fun z =>
        mul_nonneg (G_pos z).le (mismatch_nonneg _ _ _ _))
    intro b hb
    have h := (hf.div_const (b/4)).const_add (2*(b/4))
    rw [zero_div,add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by linarith : 2*(b/4) < b))] with i hi
    exact (mismatch_estimate hp (ho i) (hn i) _ (by positivity : 0 < b/4)).trans_lt hi
  have hv : Tendsto (fun i => cdf ⟪r,n i⟫) atTop (𝓝 (cdf ⟪r,e⟫)) :=
    (cdf_cont.tendsto _).comp (tendsto_const_nhds.inner ht)
  suffices H : Tendsto (fun i => gaussianAverage (U i) 1 (y i+r) - cdf ⟪r,n i⟫)
      atTop (𝓝 0) by simpa using H.add hv
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h := (hw.const_mul (Real.exp (‖r‖^2)/(ε/2))).add_const (ε/2)
  rw [mul_zero,zero_add] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_lt_self hε))] with i hi
  rw [Real.dist_eq, sub_zero]
  exact ((translated_difference hp (ho i) (hn i) (y i) r).trans
    (compare_shift hp (mismatch_meas (ho i) _ _)
      (fun z => ⟨mismatch_nonneg _ _ _ _, mismatch_le _ _ _ _⟩) r (half_pos hε))).trans_lt hi

end Profile
end Drum
end
