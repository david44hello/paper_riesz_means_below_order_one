-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RadiusMoments
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Section A3. Pass from the probability formula on finite unions
of balls to the killing identity on every open set of positive finite volume. -/

/-- The integrated killing formula tested only on nonempty finite
unions of open balls. Balls may overlap and their radii may differ. -/
def BallSurvival (μ : Measure (Path d)) (q : Heat) (t : ℝ) : Prop :=
  ∀ (c : ℕ → Euc d) (r : ℕ → ℝ), (∀ i, 0 < r i) → ∀ n : ℕ,
    let U := ⋃ i ≤ n, Metric.ball (c i) (r i)
    (∫ x in U, μ.real {p | ∀ z ∈ points p none, x + z ∈ U}) = vol U - q.value U t

def BallLaw (d : ℕ) (q : Heat) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ P : ReflectionData d q t, BallSurvival P.μ q t

variable {U : Set (Euc d)} {μ : Measure (Path d)}

/-- A measurable representative of survival on the product space. If the
complement is empty, every path survives. -/
def survivalEvent (U : Set (Euc d)) : Set (Path d × Euc d) :=
  {w | Uᶜ.Nonempty → (⨅ j : ℕ, Metric.infDist (w.2 + w.1 j) Uᶜ) ≠ 0}

theorem measurableSet_survivalEvent (U : Set (Euc d)) : MeasurableSet (survivalEvent U) := by
  by_cases hn : Uᶜ.Nonempty
  · have hm (j : ℕ) : Measurable (fun w : Path d × Euc d =>
        Metric.infDist (w.2 + w.1 j) Uᶜ) :=
      (Metric.continuous_infDist_pt _).measurable.comp
        (measurable_snd.add ((measurable_pi_apply _).comp measurable_fst))
    simp only [survivalEvent, hn, forall_true_left]
    exact (measurableSet_eq_fun (Measurable.iInf hm) measurable_const).compl
  · simp [survivalEvent, hn]

theorem mem_survivalEvent {p : Path d} (hp : FullRange (points p none))
    (ho : IsOpen U) (x : Euc d) :
    (p,x) ∈ survivalEvent U ↔ ∀ z ∈ points p none, x + z ∈ U := by
  constructor
  · intro hs z hz
    by_contra hx
    have hn : Uᶜ.Nonempty := ⟨x+z,hx⟩
    exact hs hn ((dist_criterion hp none ho hn x).mp ⟨z,hz,hx⟩)
  · intro hs hn he
    obtain ⟨z,hz,hx⟩ := (dist_criterion hp none ho hn x).mpr he
    exact hx (hs z hz)

theorem survival_probability_eq (hc : ∀ᵐ p ∂μ, FullRange (points p none))
    (ho : IsOpen U) (x : Euc d) :
    μ.real {p | ∀ z ∈ points p none, x + z ∈ U} =
      μ.real ((fun p => (p,x)) ⁻¹' survivalEvent U) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hc] with p hp
  exact (mem_survivalEvent hp ho x).symm

theorem measurable_survival_probability [IsProbabilityMeasure μ]
    (hc : ∀ᵐ p ∂μ, FullRange (points p none)) (ho : IsOpen U) :
    Measurable (fun x => μ.real {p | ∀ z ∈ points p none, x + z ∈ U}) := by
  simp_rw [survival_probability_eq hc ho]
  exact (measurable_measure_prodMk_right (μ := μ) (measurableSet_survivalEvent U)).ennreal_toReal

/-- The starting points in U whose entire translate of Z stays in U. -/
def survivingStarts (U Z : Set (Euc d)) : Set (Euc d) :=
  U ∩ {x | ∀ z ∈ Z, x + z ∈ U}

theorem swept_eq_sub_surviving {p : Path d} (hp : FullRange (points p none))
    (ho : IsOpen U) (hf : volume U < ⊤) :
    swept U (points p none) = vol U - vol (survivingStarts U (points p none)) := by
  have hm : MeasurableSet {x | ∀ z ∈ points p none, x + z ∈ U} := by
    have he : {x | ∀ z ∈ points p none, x + z ∈ U} = Prod.mk p ⁻¹' survivalEvent U :=
      Set.ext fun x => (mem_survivalEvent hp ho x).symm
    rw [he]
    exact (measurableSet_survivalEvent U).preimage measurable_prodMk_left
  have hd : U \ {x | ∀ z ∈ points p none, x + z ∈ U} = exited U (points p none) := by
    ext x
    simp [exited, hits]
  have h := measureReal_sdiff_add_inter hm hf.ne
  rw [hd] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Fubini for pointwise survival, using the same measurable representative
for all starting points. The integral on the right is the expected loss. -/
theorem integral_survival_eq [IsProbabilityMeasure μ]
    (hc : ∀ᵐ p ∂μ, FullRange (points p none)) (ho : IsOpen U) (hf : volume U < ⊤) :
    (∫ x in U, μ.real {p | ∀ z ∈ points p none, x + z ∈ U}) =
      vol U - ∫ p, swept U (points p none) ∂μ := by
  let _ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hf.ne
  let f (p : Path d) (x : Euc d) := (survivalEvent U).indicator (fun _ => (1 : ℝ)) (p,x)
  have hm := measurableSet_survivalEvent U
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict U)) :=
    (integrable_const (1 : ℝ)).indicator hm
  calc
    _ = ∫ x in U, ∫ p, f p x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine (survival_probability_eq hc ho x).trans ?_
      have hs := hm.preimage (measurable_prodMk_right (y := x))
      change _ = ∫ p, ((fun p => (p,x)) ⁻¹' survivalEvent U).indicator (fun _ => (1 : ℝ)) p ∂μ
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
    _ = ∫ p, ∫ x in U, f p x ∂volume ∂μ := (integral_integral_swap hi).symm
    _ = ∫ p, vol U - swept U (points p none) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hc] with p hp
      have hs := hm.preimage (measurable_prodMk_left (x := p))
      change (∫ x in U, (Prod.mk p ⁻¹' survivalEvent U).indicator (fun _ => (1 : ℝ)) x) =
        vol U - swept U (points p none)
      have he : Prod.mk p ⁻¹' survivalEvent U = {x | ∀ z ∈ points p none, x + z ∈ U} :=
        Set.ext fun x => mem_survivalEvent hp ho x
      rw [setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, he,
        swept_eq_sub_surviving hp ho hf, sub_sub_cancel]
      rfl
    _ = _ := by
      rw [integral_sub (integrable_const _) (swept_integrable hc none U ho hf),
        integral_const, probReal_univ, one_smul]

variable {V : ℕ → Set (Euc d)} {Z : Set (Euc d)}

theorem survivingStarts_mono (Z : Set (Euc d)) :
    Monotone (fun A => survivingStarts A Z) := by
  intro A B h x hx
  exact ⟨h hx.1, fun z hz => h (hx.2 z hz)⟩

/-- A compact translated range contained in an increasing union of open
sets lies in one member of the exhaustion, together with its starting point. -/
theorem survivingStarts_iUnion (hZ : IsCompact Z) (ho : ∀ n, IsOpen (V n))
    (hm : Monotone V) :
    ⋃ n, survivingStarts (V n) Z = survivingStarts (⋃ n, V n) Z := by
  refine Subset.antisymm
    (iUnion_subset fun n => survivingStarts_mono Z (subset_iUnion V n)) ?_
  intro x hx
  have hk : IsCompact (insert x ((fun z => x + z) '' Z)) :=
    (hZ.image (continuous_const.add continuous_id)).insert x
  have hs : insert x ((fun z => x + z) '' Z) ⊆ ⋃ n, V n := by
    rintro _ (rfl | ⟨z,hz,rfl⟩)
    · exact hx.1
    · exact hx.2 z hz
  obtain ⟨n,hn⟩ := hk.elim_directed_cover V ho hs
    (fun i j => ⟨max i j, hm (le_max_left _ _), hm (le_max_right _ _)⟩)
  exact mem_iUnion.mpr ⟨n, hn (Set.mem_insert _ _), fun z hz =>
    hn (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hz))⟩

/-- Continuity from below for ordinary volume along a finite-volume exhaustion. -/
theorem vol_tendsto_of_exhaustion (hm : Monotone V) (hu : ⋃ n, V n = U) (hf : volume U < ⊤) :
    Tendsto (fun n => vol (V n)) atTop (𝓝 (vol U)) := by
  have h := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [hu] at h
  exact (ENNReal.tendsto_toReal hf.ne).comp h

/-- The exited sets need not be increasing. Subtract the increasing
survivor volumes from the increasing domain volumes. -/
theorem swept_tendsto_of_exhaustion {p : Path d} (hp : FullRange (points p none))
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : ⋃ n, V n = U) (hf : volume U < ⊤) :
    Tendsto (fun n => swept (V n) (points p none)) atTop (𝓝 (swept U (points p none))) := by
  have hsub (n : ℕ) : V n ⊆ U := hu ▸ subset_iUnion V n
  have hvol := vol_tendsto_of_exhaustion hm hu hf
  have hsurv := vol_tendsto_of_exhaustion (V := fun n => survivingStarts (V n) (points p none))
    (U := survivingStarts U (points p none))
    ((survivingStarts_mono _).comp hm) ((survivingStarts_iUnion hp.1 ho hm).trans (by rw [hu]))
    (finite_part inter_subset_left hf)
  have hoU : IsOpen U := hu ▸ isOpen_iUnion ho
  rw [swept_eq_sub_surviving hp hoU hf]
  simp_rw [fun n => swept_eq_sub_surviving hp (ho n) (finite_part (hsub n) hf)]
  exact hvol.sub hsurv

theorem integral_swept_tendsto_of_exhaustion [IsProbabilityMeasure μ]
    (hc : ∀ᵐ p ∂μ, FullRange (points p none))
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : ⋃ n, V n = U) (hf : volume U < ⊤) :
    Tendsto (fun n => ∫ p, swept (V n) (points p none) ∂μ) atTop
      (𝓝 (∫ p, swept U (points p none) ∂μ)) := by
  have hsub (n : ℕ) : V n ⊆ U := hu ▸ subset_iUnion V n
  refine tendsto_integral_of_dominated_convergence (fun _ => vol U) ?_
    (integrable_const _) ?_ ?_
  · exact fun n =>
      (swept_integrable hc none _ (ho n) (finite_part (hsub n) hf)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ swept _ _ from ENNReal.toReal_nonneg)]
    exact measureReal_mono (inter_subset_left.trans (hsub n)) hf.ne
  · exact hc.mono fun _ hp => swept_tendsto_of_exhaustion hp ho hm hu hf

variable {q : Heat} {t : ℝ}

/-- Passage to the limit from integrated pointwise survival on an open
exhaustion. Only the tail of the exhaustion needs a survival identity. -/
theorem killing_of_exhaustion [IsProbabilityMeasure μ]
    (hc : ∀ᵐ p ∂μ, FullRange (points p none))
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : ⋃ n, V n = U) (hf : volume U < ⊤)
    (hs : ∀ᶠ n in atTop, (∫ x in V n, μ.real {p | ∀ z ∈ points p none, x + z ∈ V n}) =
      vol (V n) - q.value (V n) t)
    (hl : Tendsto (fun n => q.value (V n) t) atTop (𝓝 (q.value U t))) :
    (∫ p, swept U (points p none) ∂μ) = q.value U t := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (integral_swept_tendsto_of_exhaustion hc ho hm hu hf) hl ?_
  filter_upwards [hs] with n hn
  have hsub : V n ⊆ U := hu ▸ subset_iUnion V n
  rw [integral_survival_eq hc (ho n) (finite_part hsub hf)] at hn
  exact sub_right_inj.mp hn

/-- Cover a nonempty open set by a sequence of open balls contained in it.
A finite subcover, when one exists, can be repeated. -/
theorem ball_cover (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ (c : ℕ → Euc d) (r : ℕ → ℝ), (∀ i, 0 < r i) ∧
      ⋃ i, Metric.ball (c i) (r i) = U := by
  letI : Nonempty U := hne.to_subtype
  choose r hr hsub using fun x : U => Metric.isOpen_iff.mp ho x.val x.property
  let B := fun x : U => Metric.ball x.val (r x)
  have hc : U ⊆ ⋃ x : U, B x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    B (fun _ => Metric.isOpen_ball) hc
  exact ⟨fun i => (f i).val, fun i => r (f i), fun i => hr (f i),
    Subset.antisymm (iUnion_subset fun i => hsub (f i)) hf⟩

/-- Keep the same path law on the entire exhaustion. Every stage already
has positive volume because it includes the first ball. -/
theorem BallSurvival.killing [IsProbabilityMeasure μ] (hs : BallSurvival μ q t)
    (hc : ∀ᵐ p ∂μ, FullRange (points p none)) (hU : IsFiniteVolOpen U)
    (hl : ∀ W : ℕ → Set (Euc d), (∀ n, IsFiniteVolOpen (W n)) → Monotone W →
      (⋃ n, W n) = U → Tendsto (fun n => q.value (W n) t) atTop (𝓝 (q.value U t))) :
    (∫ p, swept U (points p none) ∂μ) = q.value U t := by
  obtain ⟨c,r,hr,he⟩ := ball_cover hU.1 (nonempty_of_measure_ne_zero hU.2.1.ne')
  let W := fun n : ℕ => ⋃ i ≤ n, Metric.ball (c i) (r i)
  have ho (n : ℕ) : IsOpen (W n) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hm : Monotone W := by
    intro i j hij
    intro x hx
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, hk.trans hij, hxk⟩
  have hsub (n : ℕ) : W n ⊆ U := by
    rw [← he]
    intro x hx
    obtain ⟨k,_,hxk⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨k,hxk⟩
  have hu : (⋃ n, W n) = U := by
    refine Subset.antisymm (iUnion_subset hsub) ?_
    rw [← he]
    intro x hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨i, le_rfl, hxi⟩⟩
  have hv (n : ℕ) : IsFiniteVolOpen (W n) := by
    have hmem : c 0 ∈ W n := mem_iUnion₂.mpr
      ⟨0, Nat.zero_le n, Metric.mem_ball_self (hr 0)⟩
    exact ⟨ho n, (ho n).measure_pos volume ⟨_, hmem⟩, finite_part (hsub n) hU.2.2⟩
  exact killing_of_exhaustion hc ho hm hu hU.2.2
    (Eventually.of_forall (hs c r hr)) (hl W hv hm hu)

end Moving
end Drum
end
