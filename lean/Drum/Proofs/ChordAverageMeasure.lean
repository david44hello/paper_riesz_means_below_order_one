-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.UpperCount

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace ChordAverage
variable {n : ℕ}


def base (n : ℕ) := Metric.ball (0 : Euc n) 1

theorem base_meas (n : ℕ) : MeasurableSet (base n) := Metric.isOpen_ball.measurableSet

def h (z : Euc n) : ℝ := √(1 - ‖z‖ ^ 2)

theorem base_mem {z : Euc n} : z ∈ base n ↔ ‖z‖ < 1 := by
  simp [base,Metric.mem_ball]

theorem hpos {z : Euc n} (hz : z ∈ base n) : 0 < h z := by
  have h1 := base_mem.mp hz
  exact sqrt_pos.mpr (by nlinarith [norm_nonneg z])

theorem hsq {z : Euc n} (hz : z ∈ base n) : h z ^ 2 = 1 - ‖z‖ ^ 2 :=
  sq_sqrt (sqrt_pos.mp (hpos hz)).le

theorem hle (z : Euc n) : h z ≤ 1 := by
  unfold h
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg ‖z‖]⟩)

theorem hzero {z : Euc n} (hz : z ∉ base n) : h z = 0 := by
  exact sqrt_eq_zero_of_nonpos (by nlinarith [le_of_not_gt (mt base_mem.mpr hz)])

theorem hcont : Continuous (h (n := n)) := by unfold h; fun_prop


/-- Restore coordinate zero from a scalar and the remaining Euclidean vector. -/
def join (p : ℝ × Euc n) : Euc (n+1) :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    (p.1,p.2.ofLp))

theorem join_preserving : MeasurePreserving (join (n := n)) volume volume := by
  have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin n))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  exact (PiLp.volume_preserving_toLp (Fin (n+1))).comp (h2.comp h1)

theorem join_injective : Function.Injective (join (n := n)) := by
  intro x y hxy
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.injective
    (congrArg WithLp.ofLp hxy)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (congrArg (WithLp.toLp 2) h2)

theorem join_zero (t : ℝ) (z : Euc n) : join (t,z) 0 = t := by
  rfl

theorem join_succ (t : ℝ) (z : Euc n) (i : Fin n) : join (t,z) i.succ = z i := by
  rfl

theorem join_norm (t : ℝ) (z : Euc n) : ‖join (t,z)‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq z]
  simp only [join_zero,join_succ,Real.norm_eq_abs,sq_abs]

theorem join_add (t x : ℝ) (z : Euc n) :
    join (t,z) + EuclideanSpace.single 0 x = join (t+x,z) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [join_zero]
  | succ i => simp [join_succ]

theorem semicircle :
    (∫ p : ℝ, √(1 - ‖p‖ ^ 2)) = π / 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc (-1 : ℝ) 1),← integral_sqrt_one_sub_sq,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  · simp
  intro x hx
  simp only [Set.mem_Ioc,not_and] at hx
  simp only [Real.norm_eq_abs,sq_abs]
  apply sqrt_eq_zero_of_nonpos
  by_cases h : -1 < x
  · nlinarith [hx h]
  nlinarith


theorem join_embedding : MeasurableEmbedding (join (n := n)) :=
  join_preserving.measurable.measurableEmbedding join_injective

theorem base_fin (n : ℕ) : volume (base n) ≠ ⊤ := measure_ball_lt_top.ne

theorem base_pos (n : ℕ) : 0 < vol (base n) :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    ⟨0,Metric.mem_ball_self one_pos⟩).ne' (base_fin n)

theorem ball_vol (n : ℕ) {r : ℝ} (hr : 0 < r) :
    vol (Metric.ball (0 : Euc n) r) = r ^ n * vol (base n) := by
  unfold vol base
  rw [Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hr _).le]

def layers (t : ℝ) (z : Euc n) :=
  (Metric.ball (0 : Euc n) t).indicator (fun _ => 2 * t) z

theorem layers_int (n : ℕ) : Integrable (Function.uncurry (layers (n := n)))
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (base n))) := by
  let _ : IsFiniteMeasure (volume.restrict (base n)) := isFiniteMeasure_restrict.mpr (base_fin n)
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by finiteness)
  let A := {p : ℝ × Euc n | dist p.2 0 < p.1}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_fst
  have hint : Integrable (fun t : ℝ => 2 * t) (volume.restrict (Set.Ioo 0 1)) :=
    (show ContinuousOn (fun t : ℝ => 2 * t) (Set.Icc 0 1) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  exact (hint.comp_fst (ν := volume.restrict (base n))).indicator hA

theorem layer_line {z : Euc n} (hz : z ∈ base n) :
    (∫ t in Set.Ioo (0 : ℝ) 1, layers t z) = h z ^ 2 := by
  have he : (fun t => layers t z) = (Set.Ioi ‖z‖).indicator (fun t => 2 * t) := by
    ext t
    simp [layers,Set.indicator,Metric.mem_ball]
  rw [he,setIntegral_indicator measurableSet_Ioi,Set.Ioo_inter_Ioi,max_eq_right (norm_nonneg _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (base_mem.mp hz).le,
    intervalIntegral.integral_const_mul,integral_id,hsq hz]
  ring


theorem layer_ball (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ z in base n, layers t z) = (2 * vol (base n)) * t ^ (n+1) := by
  unfold layers
  rw [setIntegral_indicator Metric.isOpen_ball.measurableSet,
    Set.inter_eq_right.mpr (show Metric.ball (0 : Euc n) t ⊆ base n from
      Metric.ball_subset_ball ht.2.le),
    setIntegral_const,smul_eq_mul]
  change vol (Metric.ball (0 : Euc n) t) * _ = _
  rw [ball_vol n ht.1,pow_succ]
  ring

def mass (n : ℕ) := ∫ z in base n, h z ^ 2

theorem mass_eq (n : ℕ) : mass n = 2 * vol (base n) / ((n : ℝ) + 2) := by
  unfold mass
  rw [← setIntegral_congr_fun (base_meas n) (f :=
    fun z : Euc n => ∫ t in Set.Ioo (0 : ℝ) 1, layers t z) (fun _ hz => layer_line hz),
    ← integral_integral_swap (layers_int n)]
  rw [setIntegral_congr_fun measurableSet_Ioo (g :=
    fun t => (2 * vol (base n)) * t ^ (n+1)) (fun _ ht => layer_ball n ht),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_succ]
  ring

theorem mass_pos (n : ℕ) : 0 < mass n := by
  rw [mass_eq]
  exact div_pos (mul_pos (by norm_num) (base_pos n)) (by positivity)


def density (z : Euc n) : NNReal := (h z ^ 2 / mass n).toNNReal

def law (n : ℕ) : Measure (Euc n) :=
  (volume.restrict (base n)).withDensity (fun z => density z)

theorem density_meas : Measurable (density (n := n)) :=
  ((hcont.pow 2).div_const _).measurable.real_toNNReal

theorem density_coe (z : Euc n) : (density z : ℝ) = h z ^ 2 / mass n :=
  Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (mass_pos _).le)

theorem law_integral (g : Euc n → ℝ) :
    (∫ z, g z ∂law n) = (∫ z in base n, h z ^ 2 * g z) / mass n := by
  unfold law
  rw [integral_withDensity_eq_integral_smul density_meas,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [NNReal.smul_def,smul_eq_mul,density_coe,div_mul_eq_mul_div]

theorem law_integrable {g : Euc n → ℝ}
    (hi : IntegrableOn (fun z => h z ^ 2 * g z) (base n)) : Integrable g (law n) := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul density_meas]
  apply (hi.div_const (mass n)).congr
  filter_upwards with z
  rw [NNReal.smul_def,smul_eq_mul,density_coe,div_mul_eq_mul_div]

theorem law_prob (n : ℕ) : IsProbabilityMeasure (law n) := by
  have h1 := law_integral (fun _ : Euc n => (1 : ℝ))
  simp only [mul_one,integral_const,smul_eq_mul] at h1
  change (law n).real Set.univ = mass n / mass n at h1
  rw [div_self (mass_pos _).ne'] at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h1⟩

def factor (n : ℕ) : ℝ := ((n : ℝ) + 2) / 2

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

def coord (z : Euc n) : ℝ := (√(factor n) * h z)⁻¹

def distribution (n : ℕ) : Measure ℝ := (law n).map coord

theorem coord_meas : Measurable (coord (n := n)) :=
  (measurable_const.mul hcont.measurable).inv

theorem weighted_sq {z : Euc n} (hz : z ∈ base n) :
    h z ^ 2 * coord z ^ 2 = (factor n)⁻¹ := by
  have hh := hpos hz
  have hf := factor_pos n
  unfold coord
  rw [inv_pow,mul_pow,Real.sq_sqrt hf.le]
  field_simp


theorem distribution_prob (n : ℕ) : IsProbabilityMeasure (distribution n) := by
  rw [isProbabilityMeasure_iff,distribution,Measure.map_apply coord_meas MeasurableSet.univ,
    Set.preimage_univ]
  exact (law_prob n).measure_univ

theorem distribution_nonneg (n : ℕ) : ∀ᵐ y ∂distribution n, 0 ≤ y := by
  rw [distribution,ae_map_iff coord_meas.aemeasurable measurableSet_Ici]
  filter_upwards with z
  exact inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem distribution_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (hi : IntegrableOn (fun z : Euc n => h z ^ 2 * g (coord z)) (base n)) :
    Integrable g (distribution n) := by
  rw [distribution,integrable_map_measure hg.aestronglyMeasurable coord_meas.aemeasurable]
  exact law_integrable hi

theorem distribution_integral (n : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ y, g y ∂distribution n) = (∫ z in base n, h z ^ 2 * g (coord z)) / mass n := by
  rw [distribution,integral_map coord_meas.aemeasurable hg.aestronglyMeasurable,law_integral]

theorem second_moment (n : ℕ) :
    Integrable (fun y => y ^ 2) (distribution n) ∧ (∫ y, y ^ 2 ∂distribution n) = 1 := by
  have heq : EqOn (fun z : Euc n => h z ^ 2 * coord z ^ 2)
      (fun _ => (factor n)⁻¹) (base n) := fun _ hz => weighted_sq hz
  constructor
  · apply distribution_integrable (by fun_prop)
    rw [integrableOn_congr_fun heq (base_meas n)]
    exact integrableOn_const (base_fin n)
  rw [distribution_integral n (fun y => y ^ 2) (by fun_prop),
    setIntegral_congr_fun (base_meas n) heq,setIntegral_const,smul_eq_mul,
    div_eq_iff (mass_pos n).ne',mass_eq,one_mul]
  change vol (base n) * _ = _
  unfold factor
  field_simp

end ChordAverage
end Drum
end
