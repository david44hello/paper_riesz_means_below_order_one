-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Recovery
public import Drum.Proofs.FixedDensity

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier
open ObstacleTrial

variable {d : ℕ} {S K : Set (Euc d)} {v : ℕ → Euc d → ℝ} {χ w b f g : Euc d → ℝ}

/-! Interior recovery for the obstacle argument. We keep the representative
on a compact set by splicing it into a smooth core approximation. -/

/-- Local smoothness suffices because the cutoff vanishes on a neighbourhood
of every point outside the domain. -/
private theorem localize_test (hS : IsOpen S) (hχ : χ ∈ testFunctions S)
    (hf : ContDiffOn ℝ ∞ f S) : χ * f ∈ testFunctions S := by
  refine ⟨?_, hχ.2.1.mul_right, tsupport_mul_subset_left.trans hχ.2.2⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · exact hχ.1.contDiffAt.mul (hf.contDiffAt (hS.mem_nhds hx))
  have hz : x ∉ tsupport (χ * f) := fun h => hx (hχ.2.2 (tsupport_mul_subset_left h))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

private theorem complement_cut (hχ : χ ∈ testFunctions S)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) : Cut S S (1 - χ) (penalty χ) := by
  have hu : χ ∈ testFunctions univ := ⟨hχ.1, hχ.2.1, subset_univ _⟩
  refine ⟨contDiff_const.sub hχ.1, ?_, penalty_mult hu, ?_, fun x hx hn => (hn hx).elim⟩
  · intro x
    change |1 - χ x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
    exact sub_le_self _ (hb x).1
  intro x
  have hd : Differentiable ℝ χ := hχ.1.differentiable (by simp)
  have he (i : Fin d) : pd i (1 - χ) x = -pd i χ x := by
    have h1 : HasFDerivAt (1 : Euc d → ℝ) (0 : Euc d →L[ℝ] ℝ) x :=
      hasFDerivAt_const (1 : ℝ) x
    unfold pd
    rw [(h1.sub (hd x).hasFDerivAt).fderiv, zero_sub]
    rfl
  simp only [penalty, gradSq, he, neg_sq]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- The cutoff inequality at parameter 1/2 bounds multiplication on the
smooth core, with a constant independent of the test function. -/
private theorem cut_bound (hw : Cut S S w b) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ testFunctions S,
      mass (w * g) + energy (w * g) ≤ C * (mass g + energy g) := by
  obtain ⟨B, hB⟩ := hw.major.bdd
  have hB0 := (abs_nonneg _).trans (hB 0)
  refine ⟨2 + 3 * B, by positivity, fun g hg => ?_⟩
  have hm := multMass hw.smooth.continuous hw.bound (memTest hg)
  have hq : quad b g ≤ B * mass g := by
    rw [quad, mass, ← integral_const_mul]
    exact integral_mono (hw.major.int (memTest hg)) ((sqInt (memTest hg)).const_mul B)
      fun x => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB x)) (sq_nonneg _)
  have hp := hw.form hg (1 / 2) (by norm_num)
  have hn : 0 ≤ mass g := integral_nonneg fun x => sq_nonneg _
  linarith only [hm, hq, hp, hn, energy_nonneg (pert (1 / 2) w g),
    mul_nonneg hB0 (energy_nonneg g)]

private theorem test_form_sum (hv : Modes S v) (hg : g ∈ testFunctions S) :
    HasSum (coeffSq S v g) (mass g + energy g) := by
  obtain ⟨hm, he⟩ := hv.parseval g hg
  unfold coeffSq
  simpa only [add_mul, one_mul] using hm.add he

/-- Pass a uniform form estimate on the core to an L² limit. Each finite
sum of weighted coefficients is continuous for L² convergence. -/
private theorem cut_limit (hv : Modes S v) (hw : Cut S S w b)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ g ∈ testFunctions S,
      mass (w * g) + energy (w * g) ≤ C * (mass g + energy g))
    {G : ℕ → Euc d → ℝ} (hG : ∀ m, G m ∈ testFunctions S) (hc : Converges G g)
    {a : ℕ → ℝ} {A : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hle : ∀ m, mass (G m) + energy (G m) ≤ a m) :
    Summable (coeffSq S v (w * g)) ∧ formNormSq S v (w * g) ≤ C * A := by
  have hlim := hc.mul hw.mult
  have hI (I : Finset ℕ) : ∑ i ∈ I, coeffSq S v (w * g) i ≤ C * A := by
    have ht : Tendsto (fun m => ∑ i ∈ I, coeffSq S v (w * G m) i) atTop
        (𝓝 (∑ i ∈ I, coeffSq S v (w * g) i)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (((Converges.fixed (hv.lp i)).ip hlim).pow 2).const_mul _
    refine le_of_tendsto_of_tendsto' ht (ha.const_mul C) fun m => ?_
    have hs := test_form_sum hv (hw.testS (hG m))
    exact ((hs.summable.sum_le_tsum I (fun i _ => coeff_nonneg _ _ _ i)).trans_eq
      hs.tsum_eq).trans ((hbound _ (hG m)).trans (mul_le_mul_of_nonneg_left (hle m) hC.le))
  have hs := summable_of_sum_le (coeff_nonneg S v (w * g)) hI
  exact ⟨hs, hs.tsum_le_of_sum_le hI⟩

/-- Splice a locally smooth representative into any sequence of tests
converging in L² and in the weighted coefficient norm. -/
theorem recovers_of_core_tendsto (hS : IsOpen S) (hv : Modes S v)
    (hf : ContDiffOn ℝ ∞ f S) {F : ℕ → Euc d → ℝ} (hF : ∀ n, F n ∈ testFunctions S)
    (hc : Converges F f) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, HasSum (coeffSq S v (F n - f)) (r n))
    (hk : IsCompact K) (hks : K ⊆ S) : Recovers S v K f := by
  obtain ⟨χ, hχ, hb, heq⟩ := Fixed.smooth_cutoff hS hk hks
  have hw := complement_cut hχ hb
  obtain ⟨C, hC, hbound⟩ := cut_bound hw
  refine ⟨hc.lim, ?_, ?_⟩
  · have hi := (coeff_sub hv (hc.lp 0) ((hc.lp 0).sub hc.lim)
      (test_form_sum hv (hF 0)).summable (hs 0).summable).1
    simpa only [sub_sub_cancel] using hi
  intro ε hε
  have ht : Tendsto (fun n => C * (2 * r n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hr.const_mul 2).const_mul C
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨(1 - χ) * F n + χ * f,
    (testFunctions S).add_mem (hw.testS (hF n)) (localize_test hS hχ hf), ?_, ?_⟩
  · intro x hx
    simp [heq x hx]
  rw [show f - ((1 - χ) * F n + χ * f) = (1 - χ) * (f - F n) by ring]
  have hdiff : Converges (fun m => F m - F n) (f - F n) := by
    refine ⟨fun m => (hc.lp m).sub (hc.lp n), hc.lim.sub (hc.lp n), ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hc.dist
  have ht' : Tendsto (fun m => 2 * (r m + r n)) atTop (𝓝 (2 * r n)) := by
    simpa only [zero_add] using (hr.add_const (r n)).const_mul 2
  have hd (m) := (testFunctions S).sub_mem (hF m) (hF n)
  have hle (m) : mass (F m - F n) + energy (F m - F n) ≤ 2 * (r m + r n) := by
    have h := (coeff_sub hv ((hc.lp m).sub hc.lim) ((hc.lp n).sub hc.lim)
      (hs m).summable (hs n).summable).2
    rw [sub_sub_sub_cancel_right] at h
    unfold formNormSq at h
    rwa [(test_form_sum hv (hd m)).tsum_eq, (hs m).tsum_eq, (hs n).tsum_eq] at h
  obtain ⟨hi, hle'⟩ := cut_limit hv hw hC hbound hd hdiff ht' hle
  exact ⟨hi, hle'.trans hn.le⟩

/-- Orthogonality changes just the coefficient at the chosen mode.
Thus convergence of the energies and L² convergence give convergence
of the squared form error to zero. -/
theorem interior_of_modes (hS : IsOpen S) (hv : Modes S v)
    (hu : ∀ i, ContDiffOn ℝ ∞ (v i) S) :
    ∀ K : Set (Euc d), IsCompact K → K ⊆ S → ∀ i, Recovers S v K (v i) := by
  intro K hk hks i
  obtain ⟨F, hF, hdist, he⟩ := hv.core i
  have hc : Converges F (v i) := ⟨fun n => memTest (hF n), hv.lp i, hdist⟩
  let A := 1 + dirichletEig0 S i
  let r (n : ℕ) := mass (F n) + energy (F n) + A * (1 - 2 * l2Inner (v i) (F n))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hp := (Converges.fixed (hv.lp i)).ip hc
    rw [inner_self, hv.normal] at hp
    have ha : Tendsto (fun n => mass (F n) + energy (F n)) atTop (𝓝 A) := by
      simpa only [hv.normal] using hc.norm.add he
    have h := ha.add (((hp.const_mul 2).const_sub 1).const_mul A)
    rwa [show A + A * (1 - 2 * 1) = 0 by ring] at h
  refine recovers_of_core_tendsto hS hv (hu i) hF hc hr ?_ hk hks
  intro n
  have hδ := hasSum_ite_eq i (A * (1 - 2 * l2Inner (v i) (F n)))
  refine ((test_form_sum hv (hF n)).add hδ).congr_fun ?_
  intro j
  simp only [coeffSq, inner_sub (hv.lp j) (hc.lp n) (hv.lp i), hv.orth]
  by_cases hj : j = i
  · subst j
    simp [A]
    ring
  · simp [hj]

/-- The interior field of `DomainModes` for any expansion with locally
smooth representatives. No values outside the open set are prescribed. -/
theorem interior_of_expansion (hd : 2 ≤ d) (hS : IsFiniteVolOpen S)
    (hv : ObstacleTrial.Expansion S v) (hu : ∀ i, ContDiffOn ℝ ∞ (v i) S) :
    ∀ K : Set (Euc d), IsCompact K → K ⊆ S → ∀ i, Recovers S v K (v i) :=
  interior_of_modes hS.1 (hv.modes (by omega) hS) hu

end Barrier
end Drum
end
