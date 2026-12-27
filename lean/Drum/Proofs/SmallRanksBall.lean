-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.SmallRanksRadial
public import Drum.Proofs.ProjectionFrame
public import Drum.Proofs.TransverseParts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

namespace BallEstimate

variable {d : ℕ} {v : Euc d → ℝ}

def unit (d : ℕ) := Metric.ball (0 : Euc d) 1

theorem norm_sq_lt {x : Euc d} (hx : x ∈ unit d) : ‖x‖ ^ 2 < 1 := by
  rw [unit, Metric.mem_ball, dist_zero_right] at hx
  nlinarith [norm_nonneg x]

/-- The field is multiplied by the square of a test function so the pole
at the boundary is removable. -/
def flux (v : Euc d → ℝ) (i : Fin d) : Euc d → ℝ :=
  v * fun x => v x * (a ((d : ℝ) / 2) (‖x‖ ^ 2) * ⟪x, EuclideanSpace.single i 1⟫)

theorem flux_test (hv : v ∈ testFunctions (unit d)) (i : Fin d) :
    flux v i ∈ testFunctions (unit d) := by
  have hs : tsupport (flux v i) ⊆ unit d :=
    tsupport_mul_subset_left.trans hv.2.2
  refine ⟨?_, hv.2.1.mul_right, hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ unit d
  · have hn : ContDiffAt ℝ ∞ (fun y : Euc d => ‖y‖ ^ 2) x := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
    have hm : 1 - ‖x‖ ^ 2 ≠ 0 := (sub_pos.mpr (norm_sq_lt hx)).ne'
    have ha : ContDiffAt ℝ ∞ (fun y : Euc d => a ((d : ℝ) / 2) (‖y‖ ^ 2)) x := by
      unfold a
      exact (contDiffAt_const.div (contDiffAt_const.sub hn) hm).add
        (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub hn)))
    have hi : ContDiffAt ℝ ∞ (fun y : Euc d => ⟪y, EuclideanSpace.single i 1⟫) x := by
      exact (contDiff_id.inner ℝ contDiff_const).contDiffAt
    exact hv.1.contDiffAt.mul (hv.1.contDiffAt.mul (ha.mul hi))
  have hz : x ∉ tsupport (flux v i) := fun h => hx (hs h)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

theorem flux_deriv (hv : v ∈ testFunctions (unit d)) (i : Fin d) {x : Euc d}
    (hx : x ∈ unit d) :
    let A := a ((d : ℝ) / 2) (‖x‖ ^ 2)
    let B := slope ((d : ℝ) / 2) (‖x‖ ^ 2)
    pd i (flux v i) x =
      (A + 2 * B * (x i) ^ 2) * v x ^ 2 + 2 * A * x i * v x * pd i v x := by
  intro A B
  let e : Euc d := EuclideanSpace.single i 1
  have he : ⟪x, e⟫ = x i := by simp [e, EuclideanSpace.inner_single_right]
  have hen : ‖e‖ = 1 := by simp [e]
  have ht : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have hd := deriv_a ((d : ℝ) / 2) (s := ‖x + (0 : ℝ) • e‖ ^ 2)
    (by simpa using norm_sq_lt hx)
  have hi := ht.inner ℝ (hasDerivAt_const (0 : ℝ) e)
  have hu := Transverse.pd_line (hv.1.differentiable (by simp)) i x
  have hh := hu.mul (hu.mul ((hd.comp 0 ht.norm_sq).mul hi))
  have H := (Transverse.pd_line ((flux_test hv i).1.differentiable (by simp)) i x).unique hh
  simp only [Pi.mul_apply, Function.comp_apply, zero_smul, add_zero, inner_zero_right,
    real_inner_self_eq_norm_sq, he, hen] at H
  rw [H]
  unfold A B
  simp only [one_pow]
  ring

theorem pointwise (hv : v ∈ testFunctions (unit d)) (x : Euc d) :
    lower ((d : ℝ) / 2) * v x ^ 2 ≤ gradSq v x + ∑ i, pd i (flux v i) x := by
  by_cases hx : x ∈ unit d
  · let A := a ((d : ℝ) / 2) (‖x‖ ^ 2)
    let B := slope ((d : ℝ) / 2) (‖x‖ ^ 2)
    have hp := radial_bound (ν := (d : ℝ) / 2) (by positivity) (sq_nonneg _) (norm_sq_lt hx)
    have hn : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hi (i : Fin d) :
        (A + (2 * B - A ^ 2) * (x i) ^ 2) * v x ^ 2 ≤
          pd i v x ^ 2 + pd i (flux v i) x := by
      rw [flux_deriv hv i hx]
      unfold A B
      nlinarith only [sq_nonneg (pd i v x + a ((d : ℝ) / 2) (‖x‖ ^ 2) * x i * v x)]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hn, Finset.sum_add_distrib] at hs
    refine le_trans ?_ hs
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_comm (2 * B - A ^ 2)]
    rw [show 2 * ((d : ℝ) / 2) = d by ring] at hp
    exact hp
  · have hz : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hv.2.2 h))
    have hp (i : Fin d) : pd i (flux v i) x = 0 := by
      have hn : x ∉ tsupport (flux v i) := fun h => hx ((flux_test hv i).2.2 h)
      rw [pd, fderiv_of_notMem_tsupport ℝ hn]
      rfl
    simpa [hz, hp] using Transverse.grad_nonneg v x

theorem flux_int (hv : v ∈ testFunctions (unit d)) (i : Fin d) :
    Integrable (pd i (flux v i)) :=
  (Transverse.pd_cont (flux_test hv i) i).integrable_of_hasCompactSupport
    ((flux_test hv i).2.1.fderiv_apply ℝ (EuclideanSpace.single i 1))

theorem flux_zero (hv : v ∈ testFunctions (unit d)) (i : Fin d) :
    (∫ x, pd i (flux v i) x) = 0 := by
  have h := flux_test hv i
  simpa [pd] using Transverse.pd_parts h.2.1 h.1 (v := fun _ => 1) contDiff_const i

theorem ball_energy (hv : v ∈ testFunctions (unit d)) :
    lower ((d : ℝ) / 2) * mass v ≤ energy v := by
  have hi : Integrable (fun x => v x ^ 2) :=
    (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
  have hj : Integrable (fun x => ∑ i, pd i (flux v i) x) :=
    integrable_finsetSum _ fun i _ => flux_int hv i
  have h := integral_mono (hi.const_mul _) ((Transverse.grad_int hv).add hj) (pointwise hv)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (Transverse.grad_int hv) hj,
    integral_finsetSum _ fun i _ => flux_int hv i] at h
  simp only [flux_zero hv, Finset.sum_const_zero, add_zero] at h
  exact h

/-- A lower bound on the first eigenvalue of the unit ball, proved on
the smooth compact core by integration by parts and completing a square. -/
theorem unit_lower (hd : 1 ≤ d) : lower ((d : ℝ) / 2) ≤ dirichletEig (unit d) 1 := by
  have hU : IsFiniteVolOpen (unit d) := unitBall_example d
  apply le_csInf (eigSet_nonempty hd hU.1 (nonempty hU) 0)
  rintro r ⟨V, hv, hd', hr⟩
  have hne : V ≠ ⊥ := by
    rintro h
    rw [h] at hd'
    simp at hd'
  obtain ⟨v, hv', hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact le_of_mul_le_mul_right ((ball_energy (hv hv')).trans (hr v hv'))
    (Projection.coreMassPos (hv hv') hn)

theorem unit_strict (hd : 2 ≤ d) : firstThreshold d < dirichletEig (unit d) 1 :=
  (threshold_lt hd).trans_le (unit_lower (by omega))

end BallEstimate

end PowerRanks
end Drum
