-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.UpperTrialReal
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace UpperTrial
open Projection

variable {d : ℕ} {U : Set (Euc d)}

/-! Distributional equation of the real modes via the closed form. -/

/-- The ordinary scalar Laplacian in the coordinates of the Dirichlet form. -/
def lap (v : Euc d → ℝ) (x : Euc d) : ℝ := ∑ j, pd j (pd j v) x

/-- The interior distributional equation, using zero extension for the integrals. -/
def WeakHelmholtz (U : Set (Euc d)) (a : ℝ) (f : Euc d → ℝ) : Prop :=
  ∀ v ∈ testFunctions U, (∫ x, f x * lap v x) = -a * (∫ x, f x * v x)

theorem test_pd {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (j : Fin d) :
    pd j v ∈ testFunctions U :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
   hv.2.1.fderiv_apply ℝ (EuclideanSpace.single j 1),
   (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans hv.2.2⟩

theorem test_lap {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    lap v ∈ testFunctions U := by
  have he : lap v = ∑ j, pd j (pd j v) := by ext; simp [lap]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => test_pd (test_pd hv j) j

private theorem test_int {v w : Euc d → ℝ} (hv : v ∈ testFunctions U)
    (hw : w ∈ testFunctions U) : Integrable (fun x => v x * w x) :=
  (hv.1.continuous.mul hw.1.continuous).integrable_of_hasCompactSupport
    (hv.2.1.mul_right (f' := w))

private theorem parts {v w : Euc d → ℝ} (hv : v ∈ testFunctions U)
    (hw : w ∈ testFunctions U) (j : Fin d) :
    (∫ x, v x * pd j (pd j w) x) = -(∫ x, pd j v x * pd j w x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := v) (g := pd j w) (v := EuclideanSpace.single j 1)
    (test_int (test_pd hv j) (test_pd hw j)) (test_int hv (test_pd (test_pd hw j) j))
    (test_int hv (test_pd hw j)) (fun x _ => hv.1.differentiable (by simp) x)
    (fun x _ => (test_pd hw j).1.differentiable (by simp) x)

private def D (j : Fin d) (v : testFunctions U) : testFunctions U :=
  ⟨pd j v.val, test_pd v.property j⟩

private theorem D_add (j : Fin d) (v w : testFunctions U) :
    D j (v + w) = D j v + D j w := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (v.val + w.val) x (EuclideanSpace.single j 1) = _
  rw [fderiv_add (v.property.1.differentiable (by simp) x)
    (w.property.1.differentiable (by simp) x)]
  rfl

private theorem energy_sum (v : testFunctions U) :
    energy v.val = ∑ j, ‖low (liftCore U (D j v))‖ ^ 2 := by
  simp_rw [liftMass]
  unfold energy gradSq mass
  rw [integral_finsetSum]
  · rfl
  · intro j _
    simp only [sq]
    exact test_int (test_pd v.property j) (test_pd v.property j)

/-- Polarization of Plancherel on the core. -/
private theorem core_pair (v w : testFunctions U) :
    ⟪liftCore U v, liftCore U w⟫ - ⟪low (liftCore U v), low (liftCore U w)⟫ =
      ∑ j, ⟪low (liftCore U (D j v)), low (liftCore U (D j w))⟫ := by
  have ident (u : testFunctions U) :
      ‖liftCore U u‖ ^ 2 =
        ‖low (liftCore U u)‖ ^ 2 + ∑ j, ‖low (liftCore U (D j u))‖ ^ 2 := by
    rw [liftNorm, liftMass, energy_sum]
  have ha (p q : H d) : low (p + q) = low p + low q := (lowL d).map_add p q
  have h := ident (v + w)
  simp only [D_add, map_add, ha, norm_add_sq_real, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  linarith only [h, ident v, ident w]

/-- Green's identity on the core, with both derivatives on the test. -/
theorem core_green (v w : testFunctions U) :
    ⟪low (liftCore U v), low (liftCore U ⟨lap w.val, test_lap w.property⟩)⟫ =
      ⟪low (liftCore U v), low (liftCore U w)⟫ - ⟪liftCore U v, liftCore U w⟫ := by
  rw [← (Represents.core v).inner (Represents.core _), ← neg_sub, core_pair]
  simp_rw [← (Represents.core _).inner (Represents.core _)]
  change (∫ x, v.val x * lap w.val x) = -∑ j, (∫ x, pd j v.val x * pd j w.val x)
  simp only [lap, Finset.mul_sum]
  rw [integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun j _ => parts v.property w.property j
  · exact fun j _ => test_int v.property (test_pd (test_pd w.property j) j)

/-- Closing Green's identity uses only the approximating sequence of the
form domain. The formula only uses the values of the representative. -/
theorem Represents.green {z : H d} {f w : Euc d → ℝ}
    (hf : Represents U z f) (hw : w ∈ testFunctions U) :
    (∫ x, f x * lap w x) =
      (∫ x, f x * w x) - ⟪z, liftCore U ⟨w, hw⟩⟫ := by
  let W : testFunctions U := ⟨w, hw⟩
  let L : testFunctions U := ⟨lap w, test_lap hw⟩
  change l2Inner f L.val = l2Inner f W.val - ⟪z, liftCore U W⟫
  rw [hf.inner (Represents.core L), hf.inner (Represents.core W)]
  obtain ⟨v, _, _, hv, _⟩ := hf
  have hl := (lowCont.tendsto _).comp hv
  exact tendsto_nhds_unique (hl.inner (tendsto_const_nhds (x := low (liftCore U L))))
    (((hl.inner (tendsto_const_nhds (x := low (liftCore U W)))).sub
      (hv.inner (tendsto_const_nhds (x := liftCore U W)))).congr'
        (Eventually.of_forall fun n => (core_green (v n) W).symm))

/-- Each real Dirichlet mode satisfies the literal distributional PDE. -/
theorem RealModes.distributional {b : ℕ → H d} {φ : ℕ → Euc d → ℝ}
    (hm : RealModes U b φ) (i : ℕ) :
    WeakHelmholtz U (dirichletEig0 U i) (φ i) := by
  intro w hw
  let W : testFunctions U := ⟨w, hw⟩
  rw [(hm.rep i).green hw, (spectral hm.toModes i).2 _ (Represents.core W).mem,
    ← (hm.rep i).inner (Represents.core W)]
  change l2Inner (φ i) w - (1 + dirichletEig0 U i) * l2Inner (φ i) w =
    -dirichletEig0 U i * l2Inner (φ i) w
  ring

end UpperTrial

end Drum
end
