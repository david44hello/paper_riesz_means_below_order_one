-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksBalance

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

namespace SignBalance

open ObstacleTrial

variable {d : ℕ} {U : Set (Euc d)} {u v : Euc d → ℝ}

/-! Split a test into its signs after removing a small neighborhood of
its zero level. This keeps the argument entirely on the smooth core. -/

theorem square_int (hv : v ∈ testFunctions U) : Integrable (fun x => v x ^ 2) :=
  (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

theorem indicator_test (hu : u ∈ testFunctions U) (hv : Continuous v)
    (hz : ∀ x, v x = 0 → x ∉ tsupport u) :
    (pos v).indicator u ∈ testFunctions (pos v) := by
  have hn (x) (hx : x ∉ pos v) : x ∉ tsupport ((pos v).indicator u) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    change ¬ 0 < v x at hx
    rcases (le_of_not_gt hx).eq_or_lt with h | h
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (hz x h)] with y hy
      by_cases hm : y ∈ pos v
      · exact (indicator_of_mem hm u).trans hy
      exact indicator_of_notMem hm u
    · filter_upwards [hv.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact indicator_of_notMem (show y ∉ pos v from not_lt.mpr (le_of_lt hy)) u
  have hsub : tsupport ((pos v).indicator u) ⊆ pos v :=
    fun x hx => by_contra fun h => hn x h hx
  have hk : HasCompactSupport ((pos v).indicator u) := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport u) from hu.2.1)
    intro x hx
    apply subset_tsupport
    intro he
    exact hx (by simp [Set.indicator, show u x = 0 from he])
  refine ⟨?_, hk, hsub⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ pos v
  · apply hu.1.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(pos_open hv).mem_nhds hx] with y hy
    exact indicator_of_mem hy u
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (hn x hx))

/-- A lower Rayleigh bound on each sign implies the same bound for a
function supported away from the separating level. -/
theorem sign_split {C : ℝ} (hu : u ∈ testFunctions U) (hv : Continuous v)
    (hz : ∀ x, v x = 0 → x ∉ tsupport u)
    (hp : ∀ g ∈ testFunctions (pos v), C * mass g ≤ energy g)
    (hn : ∀ g ∈ testFunctions (pos (-v)), C * mass g ≤ energy g) :
    C * mass u ≤ energy u := by
  let g := (pos v).indicator u
  let f := (pos (-v)).indicator u
  have hg : g ∈ testFunctions (pos v) := indicator_test hu hv hz
  have hf : f ∈ testFunctions (pos (-v)) := indicator_test hu hv.neg (by simpa using hz)
  have he : g + f = u := by
    ext x
    rcases lt_trichotomy 0 (v x) with h | h | h
    · simp [g, f, pos, h, not_lt.mpr h.le]
    · have he := image_eq_zero_of_notMem_tsupport (hz x h.symm)
      simp [g, f, pos, ← h, he]
    · simp [g, f, pos, h, not_lt.mpr h.le]
  have hsum (x : Euc d) :
      u x ^ 2 = g x ^ 2 + f x ^ 2 ∧ gradSq u x = gradSq g x + gradSq f x := by
    have hd : x ∉ tsupport g ∨ x ∉ tsupport f := by
      by_cases h : x ∈ tsupport g
      · exact Or.inr fun h' => disjoint_left.mp (pos_disjoint v) (hg.2.2 h) (hf.2.2 h')
      exact Or.inl h
    rw [← he, Pi.add_apply]
    have dg := hg.1.differentiable (by simp) x
    have df := hf.1.differentiable (by simp) x
    rcases hd with h | h
    · simp [gradSq, pd, fderiv_add dg df, fderiv_of_notMem_tsupport ℝ h,
        image_eq_zero_of_notMem_tsupport h]
    · simp [gradSq, pd, fderiv_add dg df, fderiv_of_notMem_tsupport ℝ h,
        image_eq_zero_of_notMem_tsupport h]
  have hm : mass u = mass g + mass f := by
    unfold mass
    rw [← integral_add (square_int hg) (square_int hf)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsum x).1)
  have hE : energy u = energy g + energy f := by
    unfold energy
    rw [← integral_add (grad_int hg) (grad_int hf)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsum x).2)
  rw [hm, mul_add, hE]
  exact add_le_add (hp g hg) (hn f hf)

theorem remove_level (hv : v ∈ testFunctions U) (b : ContDiffBump (0 : ℝ)) :
    ∀ x, v x = 0 → x ∉ tsupport (v - trunc b ∘ v) := by
  intro x hx
  rw [notMem_tsupport_iff_eventuallyEq]
  have hs : |v x| < b.rIn := by simpa [hx] using b.rIn_pos
  filter_upwards [hv.1.continuous.abs.continuousAt.eventually (gt_mem_nhds hs)] with y hy
  exact sub_eq_zero.mpr (trunc_inner b (le_of_lt hy)).symm

theorem residual_mass (hv : v ∈ testFunctions U) (b : ContDiffBump (0 : ℝ)) :
    mass v - 2 * b.rOut * (∫ x, |v x|) ≤ mass (v - trunc b ∘ v) := by
  have hu := (testFunctions U).sub_mem hv (trunc_test b hv)
  have hi := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1 (μ := volume)
  rw [sub_le_iff_le_add, mass, mass, ← integral_const_mul,
    ← integral_add (square_int hu) (hi.abs.const_mul _)]
  apply integral_mono (square_int hv) ((square_int hu).add (hi.abs.const_mul _))
  intro x
  have h := mul_le_mul_of_nonneg_right (trunc_outer b (v x)) (abs_nonneg (v x))
  rw [← abs_mul] at h
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  nlinarith only [(le_abs_self _).trans h, sq_nonneg (trunc b (v x))]

theorem split_rayleigh (hv : v ∈ testFunctions U) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ g ∈ testFunctions (pos v), C * mass g ≤ energy g)
    (hn : ∀ g ∈ testFunctions (pos (-v)), C * mass g ≤ energy g) :
    C * mass v ≤ energy v := by
  let F (ε : ℝ) := C * (mass v - 2 * ε * (∫ x, |v x|))
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (C * mass v)) := by
    have hc : Continuous F := by unfold F; fun_prop
    have h0 : F 0 = C * mass v := by simp [F]
    rw [← h0]
    exact hc.continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, by linarith⟩
  have hr := sign_split ((testFunctions U).sub_mem hv (trunc_test b hv))
    hv.1.continuous (remove_level hv b) hp hn
  exact (mul_le_mul_of_nonneg_left (residual_mass hv b) hC).trans
    (hr.trans ((le_add_of_nonneg_right (energy_nonneg _)).trans (trunc_energy b hv)))

end SignBalance

end PowerRanks
end Drum
