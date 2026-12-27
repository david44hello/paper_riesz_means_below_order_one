-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseWave

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {P : Window n} {v w : Euc (n+1) → ℝ} {U : Set (Euc (n+1))}
    {F : Frame n m} {u : ℝ → Euc m}

def crossForm (A : Mat m) (x z : Vec m) := ∑ j, ∑ k, x k * A k j * z j

theorem gram_cross (P : Window n) (h : Modes F)
    (hw : HasCompactSupport w) (hc : Continuous w) (t : ℝ) (x z : Vec m) :
    crossForm (gram P F w t) x z = ∫ y, w (P.point t y) * (synth F z y * synth F x y) := by
  have hi (j k : Fin m) : Integrable
      (fun y => x k * (w (P.point t y) * (F.row y k * F.row y j)) * z j) :=
    ((slice_integrable P t hw hc ((h.smooth k).continuous.mul
      (h.smooth j).continuous)).const_mul _).mul_const _
  unfold crossForm gram
  simp only [Matrix.of_apply, ← integral_const_mul, ← integral_mul_const]
  simp_rw [← integral_finsetSum _ (fun k _ => hi _ k)]
  rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [synth, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem L_form (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ) (t : ℝ) (x : Vec m) :
    (∑ j, ∑ k, x j * (slice P F v).L t j k * x k) =
      crossForm (gram P F (W v) t) (fun j => F.f j ^ 2 * x j) x -
      form (gram P F (kinetic v) t) x := by
  let R := gram P F (W v) t
  let z := fun j => F.f j ^ 2 * x j
  have he : crossForm R z x = crossForm R x z := by
    unfold crossForm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp [R]
    rw [gram_symm _ _ _ _ j k]
    ring
  rw [show crossForm R z x = 1/2 * (crossForm R z x + crossForm R x z) by rw [← he]; ring,
    Finset.sum_comm]
  unfold form crossForm
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L_entry]; unfold R z; ring

def potential (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ) (u : ℝ → Euc m)
    (x : Euc (n+1)) :=
  W v x * (waveSum P F u x * waveF2 P F u x) - kinetic v x * waveSum P F u x ^ 2

theorem potential_local (P : Window n) (hv : v ∈ testFunctions U) (h : Modes F)
    (hu : ContDiff ℝ 1 u) : Local v (potential P F v u) := by
  have hw := W_local hv
  have hk := kinetic_local hv
  have hs := (raw_smooth P h hu).continuous
  have hf : Continuous (waveF2 P F u) := by
    unfold waveF2 synth
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hu.continuous.comp (coord_smooth P).continuous))).mul
      ((h.smooth j).continuous.comp (drop_smooth (k := 1) _).continuous)
  exact ⟨(hw.cont.mul (hs.mul hf)).sub (hk.cont.mul (hs.pow 2)),
    fun x hx => by simp [potential, hw.zero x hx, hk.zero x hx]⟩

theorem potential_slice (P : Window n) (hv : v ∈ testFunctions U) (h : Modes F)
    (u : ℝ → Euc m) (t : ℝ) :
    (∑ j, ∑ k, u t j * (slice P F v).L t j k * u t k) = sliced P.point (potential P F v u) t := by
  have hw := W_local hv
  have hk := kinetic_local hv
  let z := fun j => F.f j ^ 2 * u t j
  have hs := (h.synth_smooth (u t)).continuous
  have hz := (h.synth_smooth z).continuous
  rw [L_form P F v t (u t), gram_cross P h (hw.compact hv.2.1) hw.cont,
    gram_form P h (hk.compact hv.2.1) hk.cont,
    ← integral_sub (slice_integrable P t (hw.compact hv.2.1) hw.cont
      (show Continuous (fun y => synth F (u t) y * synth F z y) from hs.mul hz))
      (slice_integrable P t (hk.compact hv.2.1) hk.cont
        (show Continuous (fun y => synth F (u t) y ^ 2) from hs.pow 2))]
  apply integral_congr_ae
  filter_upwards with y
  simp [potential, waveSum, waveF2, coord, Window.point, plane, z]

theorem freeForm_eq (hc : P.Covers v) (hv : v ∈ testFunctions U)
    (h : Modes F) (hu : ContDiff ℝ 1 u) :
    freeForm P.b (slice P F v).L u = (∫ t in (0 : ℝ)..P.b, ‖deriv u t‖ ^ 2) -
      ∫ x, potential P F v u x := by
  have hh := potential_local P hv h hu
  have hsup := hh.subset
  have hs := split_integral P.i P.a (hh.cont.integrable_of_hasCompactSupport (hh.compact hv.2.1))
  have hd : Continuous (fun t => ‖deriv u t‖ ^ 2) :=
    (hu.continuous_deriv (by simp)).norm.pow 2
  have he : (∫ t in (0 : ℝ)..P.b, sliced P.point (potential P F v u) t) =
      ∫ x, potential P F v u x := by
    rw [intervalIntegral.integral_of_le P.hb.le]
    refine (support_integral measurableSet_Ioc ?_).trans hs.2
    intro t ht
    by_contra hn
    apply ht
    unfold sliced
    have hz : (fun y => potential P F v u (P.point t y)) = fun _ => (0 : ℝ) := by
      ext y
      refine hh.zero _ (fun hy => hn ?_)
      simpa [Window.point, plane] using (hc _ hy).1
    rw [hz, integral_zero]
  unfold freeForm
  simp_rw [potential_slice P hv h u]
  have hh' : Integrable (sliced P.point (potential P F v u)) := hs.1
  rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) hh'.intervalIntegrable, he]

end Transverse
end Drum
end
