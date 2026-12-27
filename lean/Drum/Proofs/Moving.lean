-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingReflection
public import Drum.Proofs.MovingBridge
public import Drum.Proofs.MovingHalo
public import Drum.Proofs.MovingLevels
public import Drum.Proofs.MovingPaths
public import Drum.Proofs.MovingSuff

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A1.2. The constants used below are chosen before the sequence U. -/

variable {U : ℕ → Set (Euc d)} {σ E t τ : ℝ}

def Families (d : ℕ) (P : (ℕ → Set (Euc d)) → Prop) : Prop :=
  ∀ U, (∀ i, IsFiniteVolOpen (U i)) → Flat U → P U

theorem spectral_excess (hd : 2 ≤ d) (ho : Obstacle) (hb : SignedBound)
    (hj : HeatTraceComparison) (hl : LaplaceTests d) (hβ : BetaTests d) (ha : Approximation d)
    (hp : SmoothedProfiles d) (hc : CompactCracks d) (hw : PathLaws d) (he : Enlargements d)
    (hσ : 0 < σ) (hE : 0 < E) (hτ : 0 < τ) (hτ' : τ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ Families d (fun U => SpectralExcess U σ E τ c) := by
  obtain ⟨δ,hδ,h⟩ := he τ hτ hτ'
  obtain ⟨L,b,hL,hb',hg⟩ := obstacle_gap ho hd hδ hE hσ
  have hz := rieszNorm_pos d hσ hE
  refine ⟨b / rieszNorm d σ E, div_pos hb' hz, ?_⟩
  intro U hU hf
  obtain ⟨S,hS,h1,h2,hv,hh⟩ := h L hL U hU hf
  have ht := transfer hb hj (le_trans (by decide : 1 ≤ 2) hd) hl hβ ha hS (scale_pos hf)
    (enlarged_direct hp hw hU hf hS h1 h2 hv .trace (by simp)) hσ hE
  refine excess_of_gap (scale_pos hf) ht (vol_difference hU hS h1 hv)
    (Eventually.of_forall ?_)
  intro i
  have H := hg (S i) (U i) _ (hS i) (hU i) (h1 i) (hc _ (hU i) _ hτ hτ')
    (cracks_subset hδ hL (hh i)) (hh i)
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right H hz.le).trans_eq ?_
  unfold deficit rieszNorm
  ring

theorem heat_excess (hj : HeatTraceComparison) (hd : 2 ≤ d) (ho : Obstacle) (hb : SignedBound)
    (hk : KernelLaw d) (hr : Resolution d)
    (hp : SmoothedProfiles d) (hc : CompactCracks d) (hw : PathLaws d) (he : Enlargements d)
    (ht : 0 < t) (hτ : 0 < τ) (hτ' : τ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ Families d (fun U => ∀ q, HeatExcess U q t τ c) := by
  obtain ⟨δ,hδ,h⟩ := he τ hτ hτ'
  obtain ⟨L,b,hL,hb',hg⟩ := obstacle_gap ho hd hδ zero_lt_one zero_lt_one
  obtain ⟨a,ha,hg'⟩ := all_gaps hb hk hr (le_trans (by decide : 1 ≤ 2) hd) ht
  refine ⟨a*b, mul_pos ha hb', ?_⟩
  intro U hU hf q
  obtain ⟨S,hS,h1,h2,hv,hh⟩ := h L hL U hU hf
  refine excess_of_gap (scale_pos hf) (enlarged_heat hj (by omega) hr hp hw hU hf hS h1 h2 hv q t ht)
    (vol_difference hU hS h1 hv) (Eventually.of_forall ?_)
  intro i
  have H := hg (S i) (U i) _ (hS i) (hU i) (h1 i) (hc _ (hU i) _ hτ hτ')
    (cracks_subset hδ hL (hh i)) (hh i)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left H ha.le).trans (hg' _ _ (hS i) (hU i) (h1 i)
    ((mul_nonneg hb'.le (cap_nonneg _ _)).trans H) q)

end Moving
open Moving

/-- Theorem A1.2, conditional on the explicitly separated analytic inputs. -/
theorem movingBoundary_of_models (hj : HeatTraceComparison) (hb : SignedBound) (ho : Obstacle)
    (hk : ∀ d, 2 ≤ d → KernelLaw d)
    (hr : ∀ d, 2 ≤ d → Resolution d)
    (hw' : ∀ d, 2 ≤ d → Brownian d)
    (hm : ∀ d, 2 ≤ d → LocalModels d) : MovingBoundary := by
  intro d hd
  have hw : ∀ d, 2 ≤ d → PathLaws d := fun m h => brownian_laws (by omega) (hw' m h)
  have hp : ∀ d, 2 ≤ d → SmoothedProfiles d :=
    fun m h => smooth_profiles (by omega) (hm m h)
  have hg : ∀ d, 2 ≤ d → GoodVolume d := fun m h => models_good (hm m h)
  have hl : LaplaceTests d := laplaceTests hb (by omega)
  have hβ : BetaTests d := betaTests (by omega)
  have ha : Approximation d := approximation (by omega)
  have hc : ∀ d, 2 ≤ d → CompactCracks d := fun _ _ => compactCracks
  have he : ∀ d, 2 ≤ d → Enlargements d :=
    fun m h => enlargements (by omega) (hg m h) (hp m h)
  have hs (σ E τ : ℝ) (hσ : 0 < σ) (hE : 0 < E) (hτ : 0 < τ) (hτ' : τ < 1/2) :=
    spectral_excess hd ho hb hj hl hβ ha (hp d hd) (hc d hd)
      (hw d hd) (he d hd) hσ hE hτ hτ'
  have hh (t τ : ℝ) (ht : 0 < t) (hτ : 0 < τ) (hτ' : τ < 1/2) :=
    heat_excess hj hd ho hb (hk d hd) (hr d hd) (hp d hd) (hc d hd) (hw d hd) (he d hd) ht hτ hτ'
  constructor
  · intro U hU hf
    have H := small_heat hj (by omega) (hp d hd) (hc d hd) (hw d hd) (hr d hd) (hk d hd) hU hf
    have Hh (q : Heat) (t : ℝ) (ht : 0 < t) :
        SharpAt atTop (normHeat U q t) 1 (SmallCracks U) := by
      refine heat_sharp hf ht ?_ (fun h => H h q t ht)
      intro τ hτ hτ'
      obtain ⟨b, hb', h⟩ := hh t τ ht hτ hτ'
      exact ⟨b,hb',h U hU hf q⟩
    have Hs (σ E : ℝ) (hσ : 0 < σ) (hE : 0 < E) :
        SharpAt atTop (normSpectral U σ E) (surfaceCoeff d σ) (SmallCracks U) := by
      refine spectral_sharp hf hE ?_ ?_
      · intro τ hτ hτ'
        obtain ⟨b, hb', h⟩ := hs σ E τ hσ hE hτ hτ'
        exact ⟨b,hb',h U hU hf⟩
      · intro h
        exact transfer hb hj (by omega) hl hβ ha hU
          (scale_pos hf) (H h .trace) hσ hE
    exact ⟨fun q t ht => (Hh q t ht).1, fun σ E hσ hE => (Hs σ E hσ hE).1,
      fun q t ht => (Hh q t ht).2, fun σ E hσ hE => (Hs σ E hσ hE).2⟩
  · intro t E σ τ ht hE hσ hτ hτ'
    obtain ⟨a, ha', h⟩ := hh t τ ht hτ hτ'
    obtain ⟨b, hb', h'⟩ := hs σ E τ hσ hE hτ hτ'
    refine ⟨min a b, lt_min ha' hb', ?_⟩
    intro U hU hf
    exact combine (fun q => Excess.weaken (h U hU hf q) (fun _ => cap_nonneg _ _)
      (min_le_left _ _)) (Excess.weaken (h' U hU hf) (fun _ => cap_nonneg _ _) (min_le_right _ _))

/-- Compact window form of A4 on a common enlargement, for A7. -/
theorem movingWindow_of_models (hj : HeatTraceComparison) (hb : SignedBound)
    (hw : ∀ d, 2 ≤ d → Brownian d) (hm : ∀ d, 2 ≤ d → LocalModels d) :
    WindowEnlargement :=
  sharpEnlargement hj hb (fun d h => brownian_laws (by omega) (hw d h))
    (fun d h => smooth_profiles (by omega) (hm d h))

/-- A1.2. The A2 conditions are single-shift convergence and
continuous tests in the same signed normal coordinates. -/
theorem movingBoundary_proof (hj : HeatTraceComparison) (hb : SignedBound) (ho : Obstacle)
    (hk : ∀ d, 2 ≤ d → KernelLaw d) (hr : ∀ d, 2 ≤ d → Resolution d)
    (hw : ∀ d, 2 ≤ d → Brownian d) (F : ∀ d, 2 ≤ d → Charts d)
    (hshift : ∀ d hd, FixedShift (F d hd))
    (hlevels : ∀ d hd, Levels (F d hd)) : MovingBoundary :=
  movingBoundary_of_models hj hb ho hk hr hw fun d hd =>
    chart_models (hshift d hd) (levels_to_slices (hlevels d hd))

theorem movingWindow_proof (hj : HeatTraceComparison) (hb : SignedBound)
    (hw : ∀ d, 2 ≤ d → Brownian d) (F : ∀ d, 2 ≤ d → Charts d)
    (hshift : ∀ d hd, FixedShift (F d hd))
    (hlevels : ∀ d hd, Levels (F d hd)) : WindowEnlargement :=
  movingWindow_of_models hj hb hw fun d hd =>
    chart_models (hshift d hd) (levels_to_slices (hlevels d hd))

/-- The A7 window needs only the bridge law, and no kernel bridge or
constant-vector spectral measure. -/
theorem movingWindow_trace (hj : HeatTraceComparison) (hb : SignedBound)
    (hw : ∀ d, 2 ≤ d → ∀ t : ℝ, 0 < t → Nonempty (BrownianData d .trace t))
    (F : ∀ d, 2 ≤ d → Charts d)
    (hshift : ∀ d hd, FixedShift (F d hd))
    (hlevels : ∀ d hd, Levels (F d hd)) : WindowEnlargement := by
  refine sharpEnlargement_trace hj hb ?_ ?_
  · intro d hd t ht
    obtain ⟨P⟩ := hw d hd t ht
    exact pathData_of_projection (by omega) P
  · intro d hd
    exact smooth_profiles (by omega) (chart_models (hshift d hd) (levels_to_slices (hlevels d hd)))

/-- Assembly using the reflection distributions directly. -/
theorem movingBoundary_of_reflection (hj : HeatTraceComparison) (hb : SignedBound)
    (ho : Obstacle) (hk : ∀ d, 2 ≤ d → KernelLaw d) (hr : ∀ d, 2 ≤ d → Resolution d)
    (hw : ∀ d, 2 ≤ d → ReflectionLaws d) (F : ∀ d, 2 ≤ d → Charts d)
    (hshift : ∀ d hd, FixedShift (F d hd))
    (hlevels : ∀ d hd, Levels (F d hd)) : MovingBoundary :=
  movingBoundary_proof hj hb ho hk hr (fun d h => brownian_of_reflection (hw d h))
    F hshift hlevels

/-- The geometric conditions for each dimension, for the
same normal coordinates and conditional distributions. -/
def NormalCharts (d : ℕ) : Prop :=
  ∃ F : Charts d, FixedShift F ∧ Levels F

theorem normalChartModels {d : ℕ} (h : NormalCharts d) : LocalModels d := by
  obtain ⟨F,hshift,hlevels⟩ := h
  exact chart_models hshift (levels_to_slices hlevels)

end Drum
end
