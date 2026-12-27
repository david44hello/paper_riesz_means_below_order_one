-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialBasis

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-! ## Real representatives and their smooth approximations

The graph of the smooth embedding into real L² closes because the
L² distances agree exactly with the distances after applying low. -/

abbrev RealSpace (d : ℕ) := Lp ℝ 2 (volume : Measure (Euc d))

def physical (v : testFunctions U) : RealSpace d :=
  (v.property.1.continuous.memLp_of_hasCompactSupport v.property.2.1 (p := 2)).toLp v.val

theorem physicalAE (v : testFunctions U) :
    (physical v : Euc d → ℝ) =ᵐ[volume] v.val :=
  (v.property.1.continuous.memLp_of_hasCompactSupport v.property.2.1 (p := 2)).coeFn_toLp

theorem physicalMass (v : testFunctions U) :
    ‖physical v‖ ^ 2 = ‖low (liftCore U v)‖ ^ 2 := by
  rw [liftMass, ← real_inner_self_eq_norm_sq, L2.inner_def, mass]
  apply integral_congr_ae
  filter_upwards [physicalAE v] with x hx
  rw [Real.inner_apply, hx, sq]

theorem physicalDist (v w : testFunctions U) :
    dist (physical v) (physical w) = dist (low (liftCore U v)) (low (liftCore U w)) := by
  have he : physical (v-w) = physical v - physical w := by
    apply Lp.ext
    filter_upwards [physicalAE (v-w), physicalAE v, physicalAE w,
      Lp.coeFn_sub (physical v) (physical w)] with x hx h1 h2 h3
    rw [hx, h3, Pi.sub_apply, h1, h2]
    rfl
  have hl (u z : H d) : low (u-z) = low u - low z := (lowL d).map_sub _ _
  rw [dist_eq_norm, dist_eq_norm, ← he, ← hl, ← map_sub]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (physicalMass _)

theorem physicalInner (v w : testFunctions U) :
    ⟪physical v, physical w⟫ = ⟪low (liftCore U v), low (liftCore U w)⟫ := by
  have he := congrArg (fun x : ℝ => x^2) (physicalDist v w)
  simp only [dist_eq_norm, norm_sub_sq_real, physicalMass] at he
  linarith only [he]

/-- Simultaneous approximation in the weighted Fourier space and real L². -/
def Represents (U : Set (Euc d)) (z : H d) (f : Euc d → ℝ) : Prop :=
  ∃ (v : ℕ → testFunctions U) (F : RealSpace d), (F : Euc d → ℝ) =ᵐ[volume] f ∧
    Tendsto (fun n => liftCore U (v n)) atTop (𝓝 z) ∧
    Tendsto (fun n => physical (v n)) atTop (𝓝 F)

variable {z y : H d} {f g : Euc d → ℝ}

theorem Represents.lp (h : Represents U z f) : MemLp f 2 := by
  obtain ⟨_,F,he,_⟩ := h
  refine (Lp.memLp F).of_le ((Lp.memLp F).aestronglyMeasurable.congr he) ?_
  filter_upwards [he] with x hx
  exact le_of_eq (congrArg norm hx.symm)

theorem Represents.mem (h : Represents U z f) : z ∈ form U := by
  obtain ⟨v,_,_,hv,_⟩ := h
  exact mem_closure_of_tendsto hv (Eventually.of_forall fun n => LinearMap.mem_range_self _ (v n))

theorem Represents.core (v : testFunctions U) :
    Represents U (liftCore U v) v.val :=
  ⟨fun _ => v, physical v, physicalAE v, tendsto_const_nhds, tendsto_const_nhds⟩

theorem Represents.enlarge {V : Set (Euc d)} (h : Represents U z f) (hu : U ⊆ V) :
    Represents V z f := by
  obtain ⟨v,F,he,hv,hF⟩ := h
  exact ⟨fun n => ⟨(v n).val, (v n).property.1, (v n).property.2.1,
    (v n).property.2.2.trans hu⟩, F, he, hv, hF⟩

theorem Represents.inner (h : Represents U z f) (k : Represents U y g) :
    l2Inner f g = ⟪low z, low y⟫ := by
  obtain ⟨v,F,he,hv,hF⟩ := h
  obtain ⟨w,G,he',hw,hG⟩ := k
  have him : ⟪F, G⟫ = ⟪low z, low y⟫ :=
    tendsto_nhds_unique (hF.inner hG) ((((lowCont.tendsto _).comp hv).inner
      ((lowCont.tendsto _).comp hw)).congr' (Eventually.of_forall fun n => (physicalInner _ _).symm))
  rw [← him, L2.inner_def, l2Inner]
  apply integral_congr_ae
  filter_upwards [he, he'] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem Represents.mass_eq (h : Represents U z f) : mass f = ‖low z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← h.inner h]
  simp only [mass, l2Inner, sq]

theorem representative (hz : z ∈ form U) :
    ∃ f, Represents U z f ∧ ∀ x ∉ U, f x = 0 := by
  obtain ⟨v, hv⟩ := formSeq hz
  have hc : CauchySeq (fun n => physical (v n)) := by
    rw [Metric.cauchySeq_iff]
    simpa only [physicalDist, Function.comp_apply] using
      Metric.cauchySeq_iff.mp (((lowCont.tendsto _).comp hv).cauchySeq)
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨U.indicator F, ⟨v, F, ?_, hv, hF⟩, fun _ hx => Set.indicator_of_notMem hx _⟩
  obtain ⟨a, _, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.mpr (fun n => physicalAE (v (a n)))] with x hx he
  by_cases h : x ∈ U
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h]
  refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  change 0 = physical (v (a n)) x
  rw [he n]
  by_contra hne
  exact h ((v (a n)).property.2.2 (subset_tsupport _ (Function.mem_support.mpr (Ne.symm hne))))

/-- An orthonormal family of real, zero-extended Dirichlet modes. -/
structure RealModes (U : Set (Euc d)) (b : ℕ → H d) (φ : ℕ → Euc d → ℝ)
    : Prop extends Modes U b where
  rep : ∀ i, Represents U (b i) (φ i)
  off : ∀ i, ∀ x ∉ U, φ i x = 0

theorem makeRealModes (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) :
    ∃ (b : ℕ → H d) (φ : ℕ → Euc d → ℝ), RealModes U b φ := by
  obtain ⟨b,hb⟩ := makeModes hd hU
  choose φ hr hs using fun i => representative (hb.mem i)
  exact ⟨b, φ, hb, hr, hs⟩

variable {b : ℕ → H d} {φ : ℕ → Euc d → ℝ}

theorem RealModes.orth_real (hm : RealModes U b φ) (i j : ℕ) :
    l2Inner (φ i) (φ j) = if i = j then 1 else 0 := by
  rw [(hm.rep i).inner (hm.rep j)]
  split_ifs with h
  · subst j
    rw [real_inner_self_eq_norm_sq, hm.unit]
  · exact hm.orth i j h

theorem RealModes.series (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hm : RealModes U b φ) (h : Represents U z f) :
    HasSum (fun i => l2Inner (φ i) f ^ 2) (mass f) ∧
    HasSum (fun i => dirichletEig0 U i * l2Inner (φ i) f ^ 2)
      (‖z‖ ^ 2 - ‖low z‖ ^ 2) := by
  have he (i) := (hm.rep i).inner h
  simp_rw [he, h.mass_eq]
  exact parseval hd hU hm.toModes h.mem

theorem RealModes.expansion (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hm : RealModes U b φ) : Trial.Expansion U φ := by
  refine ⟨fun i => ⟨(hm.rep i).lp, (hm.rep i).mass_eq.trans (hm.unit i)⟩, ?_⟩
  intro w hw
  have h := hm.series hd hU (Represents.core (⟨w, hw⟩ : testFunctions U))
  rw [liftNorm, liftMass, add_sub_cancel_left] at h
  exact h

end UpperTrial

end Drum
end
