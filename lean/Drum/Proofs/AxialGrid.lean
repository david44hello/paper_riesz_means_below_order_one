-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialNodes

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {V H G Y : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {n : ℕ}

variable {L : Free H} {h : ℝ}

/-- On a finite grid, D is the exterior half-power and N the quarter-power.
The identities are only imposed on sampled test functions. -/
structure Grid (V H : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {L : Free H} (h : ℝ) (J : Fin n → Slab L) where
  x : Fin (n+1) → V →ₗ[ℝ] H
  first : x 0 = 0
  last : x (Fin.last n) = 0
  supp : ∀ (i : Fin n) v, x i.castSucc v ∈ (J i).support ∧ x i.succ v ∈ (J i).support
  D : H →ₗ[ℝ] H
  N : H →ₗ[ℝ] H
  exterior : ∀ i : Fin n, FrameBound (N.comp (center (x i.castSucc) (x i.succ)))
    ((J i).CM.comp (center (x i.castSucc) (x i.succ))) (J i).plus
  high_eq : ∀ (i : Fin n) v, L.high (mid (x i.castSucc v) (x i.succ v)) =
    ‖D (mid (x i.castSucc v) (x i.succ v))‖^2
  quarter : ∀ (i : Fin n) v, ‖N (x i.succ v)‖^2 - ‖N (x i.castSucc v)‖^2 =
    2 * ⟪L.P.M (x i.succ v - x i.castSucc v),D (mid (x i.castSucc v) (x i.succ v))⟫

namespace Grid
variable {J : Fin n → Slab L} (g : Grid V H h J)

def u (i : Fin n) := center (g.x i.castSucc) (g.x i.succ)
def dx (i : Fin n) := g.x i.succ - g.x i.castSucc

def input :=
  bundle (stack fun i => (√h)⁻¹ • (L.P.M.comp (g.dx i)))
    (stack fun i => √h • (g.D.comp (g.u i)))

def q (v : V) := ∑ i : Fin n,
  (‖g.dx i v‖^2/h - h * (‖L.F (g.u i v)‖^2 - L.high (g.u i v)))

theorem input_norm (hh : 0 < h) (v : V) :
    ‖g.input v‖^2 = ∑ i : Fin n, (‖L.P.M (g.dx i v)‖^2 / h + h * ‖g.D (g.u i v)‖^2) := by
  rw [input,norm_bundle,norm_stack,norm_stack,Finset.sum_add_distrib]
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,inv_pow,Real.sq_sqrt hh.le,div_eq_inv_mul]

theorem evaluation (hh : 0 < h) (v : V) (k : Fin (n+1)) :
    2 * ‖g.N (g.x k v)‖^2 ≤ ‖g.input v‖^2 := by
  let a := fun i => ‖g.N (g.x i v)‖^2
  rw [input_norm g hh]
  refine (two_crossings a (by simp [a,g.first]) (by simp [a,g.last]) k).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  unfold a
  rw [g.quarter]
  exact two_inner hh _ _

theorem middle (hh : 0 < h) (i : Fin n) (v : V) :
    2 * ‖g.N (g.u i v)‖^2 ≤ ‖g.input v‖^2 := by
  rw [u,center_apply,← map_mid]
  linarith [norm_mid (g.N (g.x i.castSucc v)) (g.N (g.x i.succ v)),
    g.evaluation hh v i.castSucc,g.evaluation hh v i.succ]

theorem change_form (hh : 0 < h) (v : V) :
    (∑ i, modAction h (J i) (g.x i.castSucc v) (g.x i.succ v)) =
      g.q v - 2/3*‖g.input v‖^2 + 3/2*(∑ i, h*‖(J i).CM (g.u i v)‖^2) := by
  rw [g.input_norm hh,q,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [modAction,Slab.modified,dx,u,center_apply,LinearMap.sub_apply,
    L.P.norm_A,g.high_eq]
  ring

theorem reduced (hh : 0 < h) (hq : ∀ v : V, v ≠ 0 → g.q v < 0) :
    ∃ W : Submodule ℝ V,
      (Module.finrank ℝ V:ℝ) ≤ Module.finrank ℝ W + 9/4*(∑ i, h * (J i).plus / 2) ∧
      ∀ v : W, v ≠ 0 →
        (∑ i, modAction h (J i) (g.x i.castSucc v) (g.x i.succ v)) < 0 := by
  obtain ⟨W,hdim,hw⟩ := many g.input (fun i => g.N.comp (g.u i)) (fun i => (J i).CM.comp (g.u i)) hh
    (fun i => (J i).plus) g.exterior (g.middle hh)
  refine ⟨W,hdim,fun v hv => ?_⟩
  have hn : (v : V) ≠ 0 := fun hz => hv (Subtype.ext hz)
  have hh' := hw v v.property
  simp only [LinearMap.comp_apply] at hh'
  rw [g.change_form hh]
  linarith [hq v hn]

theorem count (fin : FinitePhase) (hh : 0 < h)
    (hq : ∀ v : V, v ≠ 0 → g.q v < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * (J i).price := by
  obtain ⟨W,hdim,hw⟩ := g.reduced hh hq
  let y := fun i => (g.x i).comp W.subtype
  have hy := adapted_phase fin hh J y (by simp [y,g.first]) (by simp [y,g.last])
    (fun i v => g.supp i v) hw
  have hdim' := mul_le_mul_of_nonneg_left hdim Real.pi_pos.le
  calc
    _ ≤ (∑ i, h * (J i).speed) + π*(9/4*(∑ i, h*(J i).plus/2)) := by linarith
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Slab.price
      ring

end Grid

end Axial
end Drum
end
