-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingCharts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! From continuous A2 level tests to fixed-height bands. -/

def Test01 {α : Type*} [TopologicalSpace α] (f : α → ℝ) :=
  Continuous f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- A2 level law against continuous products of a compactly supported
height test and a bounded continuous direction test. -/
def Levels (F : Charts d) : Prop :=
  ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U →
  let C := F.frame U
  (∀ i, Measurable (C.s i) ∧ Measurable (C.n i)) ∧
  ∀ g : ℝ → ℝ, Test01 g → HasCompactSupport g →
    ∀ f : Euc d → ℝ, Test01 f →
      (∀ᶠ i in atTop, Integrable (fun x => g (C.s i x) * f (C.n i x))) ∧
      Tendsto (fun i => (∫ x, g (C.s i x) * f (C.n i x)) / scale U i -
        (∫ t, g t) * ∫ n, f n ∂C.ν i) atTop (𝓝 0)

def taper (p q h x : ℝ) := max 0 (min 1 (min ((x-p)/h) ((q-x)/h)))

variable {p q h : ℝ}

theorem taper_zero (hh : 0 < h) {x : ℝ} (hx : x ∉ Ioc p q) : taper p q h x = 0 := by
  unfold taper
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  simp only [mem_Ioc,not_and_or,not_lt,not_le] at hx
  rcases hx with h1|h2
  · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)

theorem taper_one (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioc (p+h) (q-h)) :
    taper p q h x = 1 := by
  unfold taper
  rw [min_eq_left (le_min ((le_div_iff₀ hh).mpr (by linarith [hx.1]))
    ((le_div_iff₀ hh).mpr (by linarith [hx.2]))),max_eq_right zero_le_one]

theorem taper_test (p q h : ℝ) : Test01 (taper p q h) :=
  ⟨by unfold taper; fun_prop,fun x =>
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩

theorem taper_support (p q : ℝ) (hh : 0 < h) : HasCompactSupport (taper p q h) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p) (b := q))
  intro x hx
  by_contra hn
  exact hx (taper_zero hh (fun hy => hn (Ioc_subset_Icc_self hy)))

theorem taper_integral (hh : 0 < h) (hp : p < q) :
    q-p-2*h ≤ (∫ x, taper p q h x) ∧ (∫ x, taper p q h x) ≤ q-p := by
  have hi : Integrable (taper p q h) := (taper_test p q h).1.integrable_of_hasCompactSupport (taper_support p q hh)
  have he (a b : ℝ) : (∫ x, (Ioc a b).indicator (fun _ => (1:ℝ)) x) = max (b-a) 0 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,Real.volume_real_Ioc]
    simp [max_def]
  have hc (a b : ℝ) : Integrable ((Ioc a b).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  constructor
  · have H := integral_mono (hc (p+h) (q-h)) hi (by
      intro x
      by_cases hx : x ∈ Ioc (p+h) (q-h)
      · rw [Set.indicator_of_mem hx,taper_one hh hx]
      · rw [Set.indicator_of_notMem hx]
        exact (taper_test _ _ _).2 x |>.1)
    rw [he] at H
    exact (le_max_of_le_left (by linarith)).trans H
  · have H := integral_mono hi (hc p q) (by
      intro x
      by_cases hx : x ∈ Ioc p q
      · rw [Set.indicator_of_mem hx]
        exact ((taper_test _ _ _).2 x).2
      · rw [Set.indicator_of_notMem hx,taper_zero hh hx])
    rwa [he,max_eq_left (sub_nonneg.mpr hp.le)] at H

theorem taper_sandwich {x : ℝ} (hh : 0 < h) :
    taper p q h x ≤ (Ioc p q).indicator (fun _ => (1:ℝ)) x ∧
    (Ioc p q).indicator (fun _ => (1:ℝ)) x ≤ taper (p-h) (q+h) h x := by
  by_cases hx : x ∈ Ioc p q
  · have hx' : x ∈ Ioc (p-h+h) (q+h-h) := by simpa using hx
    rw [Set.indicator_of_mem hx,taper_one hh hx']
    exact ⟨((taper_test _ _ _).2 _).2,le_rfl⟩
  · rw [Set.indicator_of_notMem hx,taper_zero hh hx]
    exact ⟨le_rfl,((taper_test _ _ _).2 _).1⟩

theorem levels_to_slices {F : Charts d} (hl : Levels F) (U : ℕ → Set (Euc d))
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) : SliceLaw (scale U) (F.frame U) := by
  let C := F.frame U
  obtain ⟨hm,h⟩ := hl U hU hf
  refine ⟨hm,?_⟩
  intro p q hp
  have hm' (i : ℕ) : MeasurableSet (slice C i p q) := (hm i).1 measurableSet_Ioc
  have h0 : Test01 (fun _ : Euc d => (1:ℝ)) :=
    ⟨continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hfinite : ∀ᶠ i in atTop, volume (slice C i p q) < ⊤ := by
    filter_upwards [(h _ (taper_test (p-1) (q+1) 1) (taper_support _ _ zero_lt_one) _ h0).1]
      with i hi
    have H : IntegrableOn (fun _ : Euc d => (1:ℝ)) (slice C i p q) := by
      apply IntegrableOn.congr_fun (hi.integrableOn)
      · intro x hx
        have hx' : C.s i x ∈ Ioc (p-1+1) (q+1-1) := by
          simpa using (show C.s i x ∈ Ioc p q from hx)
        change taper (p-1) (q+1) 1 (C.s i x) * 1 = 1
        rw [taper_one zero_lt_one hx',one_mul]
      · exact hm' i
    exact ((integrableOn_const_iff (by simp)).mp H).resolve_left (by simp)
  refine ⟨hfinite,?_⟩
  intro f hfc hfb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := ε/4
  have hu : 0 < u := by unfold u; positivity
  have h4 : ε = 4*u := by unfold u; ring
  have hL := h _ (taper_test p q u) (taper_support _ _ hu) f ⟨hfc,hfb⟩
  have hR := h _ (taper_test (p-u) (q+u) u) (taper_support _ _ hu) f ⟨hfc,hfb⟩
  filter_upwards [scale_pos hf,hfinite,hL.1,hR.1,hL.2.eventually (lt_mem_nhds (neg_neg_of_pos hu)),
    hR.2.eventually (gt_mem_nhds hu)] with i hi hfi hiL hiR hl' hr'
  let := (C.normal i).1
  have hF := normal_integrable C i hfc
  have hF0 : 0 ≤ ∫ n, f n ∂C.ν i := integral_nonneg fun n => (hfb n).1
  have hF1 : (∫ n, f n ∂C.ν i) ≤ 1 := by
    simpa using integral_mono hF (integrable_const (1:ℝ)) (fun n => (hfb n).2)
  have hI : IntegrableOn (fun x => f (C.n i x)) (slice C i p q) := by
    refine (integrableOn_const (C := (1:ℝ)) hfi.ne).mono'
      (hfc.measurable.comp (hm i).2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hfb _).1]
    exact (hfb _).2
  have hj := hI.integrable_indicator (hm' i)
  have H1 := integral_mono hiL hj (fun x => by
    rw [show (slice C i p q).indicator (fun y => f (C.n i y)) x =
      (Ioc p q).indicator (fun _ => (1:ℝ)) (C.s i x) * f (C.n i x) by
        by_cases hx : x ∈ slice C i p q
        · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show C.s i x ∈ Ioc p q from hx),one_mul]
        · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show C.s i x ∉ Ioc p q from hx),
            zero_mul]]
    exact mul_le_mul_of_nonneg_right (taper_sandwich hu).1 (hfb _).1)
  have H2 := integral_mono hj hiR (fun x => by
    rw [show (slice C i p q).indicator (fun y => f (C.n i y)) x =
      (Ioc p q).indicator (fun _ => (1:ℝ)) (C.s i x) * f (C.n i x) by
        by_cases hx : x ∈ slice C i p q
        · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show C.s i x ∈ Ioc p q from hx),one_mul]
        · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show C.s i x ∉ Ioc p q from hx),
            zero_mul]]
    exact mul_le_mul_of_nonneg_right (taper_sandwich hu).2 (hfb _).1)
  rw [integral_indicator (hm' i)] at H1 H2
  have ha := mul_le_mul_of_nonneg_right (taper_integral hu hp).1 hF0
  have hb := mul_le_mul_of_nonneg_right
    (taper_integral hu (show p-u < q+u by linarith)).2 hF0
  have hc := mul_le_mul_of_nonneg_left hF1 hu.le
  rw [Real.dist_eq,sub_zero,abs_lt]
  unfold C at *
  constructor <;> linarith only [div_le_div_of_nonneg_right H1 hi.le,
    div_le_div_of_nonneg_right H2 hi.le,ha,hb,hc,hl',hr',h4,hu]

end Moving
end Drum
end
