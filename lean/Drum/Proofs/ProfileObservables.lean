-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileCharts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Bounded phase tests. On the compact height support, division by the
crossing probability is harmless. A positive floor makes the tests
globally bounded even off the support. -/

def observation (hd : 1 ≤ d) (U : Set (Euc d)) (b : Bool) (i : ℕ)
    (g : ℝ → ℝ) (f : Euc d → ℝ) (δ : ℝ) (x : Euc d) : ℝ :=
  δ * g (offset b i (height U x)) * f (direction hd U x) /
    max δ (factor b (gaussianAverage U 1 x))

def scalarObs (b : Bool) (g : ℝ → ℝ) (f : Euc d → ℝ) (δ : ℝ) (e : Euc d) (s : ℝ) : ℝ :=
  δ * g (sign b*s) * f e / max δ (1-cdf s)

def amplitude (b : Bool) (g : ℝ → ℝ) := ∫ s in Ioi (0:ℝ), g (sign b * s)

variable {δ R : ℝ} {g : ℝ → ℝ} {f : Euc d → ℝ}

theorem ratio_bounds (hd : 0 < δ) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (v : ℝ) :
    0 ≤ δ * a * b / max δ v ∧ δ * a * b / max δ v ≤ 1 := by
  have hp := hd.trans_le (le_max_left δ v)
  have h := mul_nonneg hd.le ha.1
  refine ⟨div_nonneg (mul_nonneg h hb.1) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  rw [one_mul]
  exact (mul_le_of_le_one_right h hb.2).trans
    ((mul_le_of_le_one_right hd.le ha.2).trans (le_max_left _ _))

theorem observation_probe (hd : 1 ≤ d) (hp : Projections d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (b : Bool) (i : ℕ) (hg : Test01 g) (hf : Test01 f) (hδ : 0 < δ) :
    Probe (observation hd U b i g f δ) := by
  refine ⟨?_,fun x => ratio_bounds hδ (hg.2 _) (hf.2 _) _⟩
  have h1 := direction_meas hd hp hU
  have h2 := (height_cont hd hp hU).measurable
  have h3 := (offset_cont b i).measurable
  have h4 := (gaussian_continuous hU).measurable
  have h5 := (factor_cont b).measurable
  have h6 := hg.1.measurable
  have h7 := hf.1.measurable
  unfold observation
  fun_prop

theorem observation_pattern (hd : 1 ≤ d) (hp : Projections d) {U : ℕ → Set (Euc d)}
    (hU : ∀ i, IsFiniteVolOpen (U i)) (b : Bool) (hg : Test01 g) (hf : Test01 f) (hδ : 0 < δ) :
    Pattern U b (fun i => observation hd (U i) b i g f δ) (scalarObs b g f δ) := by
  refine ⟨fun i => observation_probe hd hp (hU i) b i hg hf hδ,?_,?_⟩
  · intro e _
    refine ⟨?_,fun s => ratio_bounds hδ (hg.2 _) (hf.2 _) _⟩
    have h1 := cdf_cont.measurable
    have h2 := hg.1.measurable
    unfold scalarObs
    fun_prop
  intro k hk y n e hn ht hfl z hz l hl
  have hV : ∀ i, IsFiniteVolOpen (U (k i)) := fun i => hU _
  let w := (1-l) • disp b z
  have h1 := tangent_offset b hp hV hk hn ht hfl hz hl
  have h2 := tangent_direction hd hp hV hn ht hfl w
  have h3 := tangent_limit hp (fun i => (hV i).1) hn ht hfl w
  rw [show ⟪w,e⟫ = _ from projected_back b e z l] at h3
  have h4 := ((factor_cont b).tendsto _).comp h3
  rw [factor_cdf] at h4
  have h5 := ((hg.1.tendsto _).comp h1).const_mul δ
  have h6 := (hf.1.tendsto _).comp h2
  exact (h5.mul h6).div ((tendsto_const_nhds (x := δ)).max h4)
    (hδ.trans_le (le_max_left _ _)).ne'

theorem amplitude_sum (hg : Test01 g) (hc : HasCompactSupport g) :
    amplitude true g + amplitude false g = ∫ t, g t := by
  have h := integral_add_compl (μ := volume) (s := Iic (0:ℝ)) measurableSet_Iic
    (hg.1.integrable_of_hasCompactSupport hc)
  rw [compl_Iic] at h
  simp only [amplitude,sign,Bool.false_eq_true,ite_false,ite_true,neg_mul,one_mul,
    integral_comp_neg_Ioi,neg_zero]
  exact (add_comm _ _).trans h

theorem height_support (hc : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, g x ≠ 0 → |x| ≤ R := by
  obtain ⟨R,hr,hs⟩ := hc.isBounded.subset_ball_lt 0 (0:ℝ)
  exact ⟨R,hr,fun x hx => by
    simpa using (Metric.mem_ball.mp (hs (subset_tsupport g hx))).le⟩

theorem scalar_obs_ideal (b : Bool) (hs : ∀ x, g x ≠ 0 → |x| ≤ R) (f : Euc d → ℝ)
    (e : Euc d) :
    ideal (scalarObs b g f (1 - cdf R)) e = (1 - cdf R) * amplitude b g * f e := by
  let δ := 1 - cdf R
  have he (s : ℝ) : (1-cdf s) * scalarObs b g f δ e s = δ * g (sign b*s) * f e := by
    unfold scalarObs
    by_cases h : g (sign b*s) = 0
    · simp [h]
    · have ht := hs _ h
      have h1 : |sign b| = 1 := by cases b <;> simp [sign]
      rw [abs_mul, h1, one_mul] at ht
      have h2 : δ ≤ 1 - cdf s := sub_le_sub_left (cdf_mono.monotone ((le_abs_self _).trans ht)) _
      rw [max_eq_right h2, mul_div_cancel₀ _ (sub_pos.mpr (cdf_lt _)).ne']
  change ideal (scalarObs b g f δ) e = δ * amplitude b g * f e
  unfold ideal amplitude
  simp_rw [he,integral_mul_const,integral_const_mul]

theorem floor_bound {A : Set (Euc d)} (hd : 1 ≤ d) (hp : Projections d)
    (hA : IsFiniteVolOpen A) (b : Bool) (i : ℕ) (x : Euc d)
    (h : |offset b i (height A x)| ≤ R) :
    1 - cdf R ≤ factor b (gaussianAverage A 1 x) := by
  obtain ⟨hx,hx'⟩ := avg_range hd hp hA x
  have hq : cdf (height A x) = gaussianAverage A 1 x := cdf_quantile hx hx'
  cases b
  · change 1 - cdf R ≤ gaussianAverage A 1 x
    rw [← cdf_neg,← hq]
    exact cdf_mono.monotone ((abs_le.mp h).1.trans (min_le_left _ _))
  · change 1 - cdf R ≤ 1 - gaussianAverage A 1 x
    rw [← hq]
    exact sub_le_sub_left (cdf_mono.monotone ((le_max_left _ _).trans (abs_le.mp h).2)) _

theorem observation_identity (hd : 1 ≤ d) (hp : Projections d) {A : Set (Euc d)}
    (hA : IsFiniteVolOpen A) (b : Bool) (i : ℕ) (hs : ∀ t, g t ≠ 0 → |t| ≤ R)
    (f : Euc d → ℝ) (x : Euc d) :
    weight b A x * observation hd A b i g f (1-cdf R) x =
    ind (side b A) x * ((1-cdf R) * g (signedHeight A i x) * f (direction hd A x)) := by
  by_cases hx : x ∈ side b A
  · rw [height_on_side _ _ _ hx, weight, ind, Set.indicator_of_mem hx,one_mul,one_mul,
      observation]
    by_cases hh : g (offset b i (height A x)) = 0
    · simp [hh]
    have hm := floor_bound hd hp hA b i x (hs _ hh)
    rw [max_eq_right hm,mul_div_cancel₀ _ ((sub_pos.mpr (cdf_lt R)).trans_le hm).ne']
  · simp [weight,ind,hx]

theorem combined_observation (hd : 1 ≤ d) (hp : Projections d) {A : Set (Euc d)}
    (hA : IsFiniteVolOpen A) (i : ℕ) (hs : ∀ t, g t ≠ 0 → |t| ≤ R)
    (f : Euc d → ℝ) (x : Euc d) :
    weight true A x * observation hd A true i g f (1-cdf R) x +
      weight false A x * observation hd A false i g f (1-cdf R) x =
      (1-cdf R) * (g (signedHeight A i x) * f (direction hd A x)) := by
  rw [observation_identity hd hp hA _ _ hs,observation_identity hd hp hA _ _ hs]
  by_cases hx : x ∈ A <;> simp [side,ind,hx,mul_assoc]

end Profile
end Drum
end
