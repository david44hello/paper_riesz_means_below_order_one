-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseMatrix
public import Drum.Proofs.TransverseParts

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ}

/-- The slab and a compact transverse multiplier equal to one wherever
the Dirichlet test can contribute. -/
structure Window (n : ℕ) where
  i : Fin (n+1)
  a : ℝ
  b : ℝ
  hb : 0 < b
  χ : Euc n → ℝ
  smooth : Smooth χ
  compact : HasCompactSupport χ
  bound : ∀ y, χ y ∈ Icc (0 : ℝ) 1

def Window.Covers (P : Window n) (v : Euc (n+1) → ℝ) : Prop :=
  ∀ x ∈ tsupport v, x P.i - P.a ∈ Ioc 0 P.b ∧ P.χ (drop P.i x) = 1

def Window.point (P : Window n) := plane P.i P.a

theorem exists_window {v : Euc (n+1) → ℝ} (hv : HasCompactSupport v) (i : Fin (n+1)) :
    ∃ P : Window n, P.i = i ∧ P.Covers v := by
  have ht : IsCompact (tsupport v) := hv
  obtain ⟨R, hR⟩ := (ht.image (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).isBounded.subset_closedBall 0
  obtain ⟨S, hS⟩ := (ht.image (drop_smooth (k := 1) i).continuous).isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : Euc n) := ⟨|S| + 1, |S| + 2, by positivity, by linarith⟩
  refine ⟨⟨i, -(|R| + 1), 2 * (|R| + 1), by positivity, χ, χ.contDiff,
    χ.hasCompactSupport, fun _ => ⟨χ.nonneg, χ.le_one⟩⟩, rfl, ?_⟩
  intro x hx
  have hs : |x i| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR (mem_image_of_mem _ hx)
  constructor
  · change 0 < x i - -(|R| + 1) ∧ x i - -(|R| + 1) ≤ 2 * (|R| + 1)
    constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, le_abs_self R]
  · apply χ.one_of_mem_closedBall
    exact Metric.closedBall_subset_closedBall (show S ≤ |S| + 1 by linarith [le_abs_self S])
      (hS (mem_image_of_mem _ hx))

theorem pd_zero {u : Euc d → ℝ} {x : Euc d} (h : x ∉ tsupport u) (i : Fin d) : pd i u x = 0 := by
  have he : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds h] with y hy
    exact not_ne_iff.mp (fun hn => hy (subset_tsupport u hn))
  unfold pd
  rw [he.fderiv_eq]
  simp

theorem grad_zero {u : Euc d → ℝ} {x : Euc d} (h : x ∉ tsupport u) : gradSq u x = 0 := by
  simp [gradSq, pd_zero h]

structure Local (v w : Euc d → ℝ) : Prop where
  cont : Continuous w
  zero : ∀ x, x ∉ tsupport v → w x = 0

theorem Local.subset {w : Euc d → ℝ} (h : Local v w) : tsupport w ⊆ tsupport v :=
  closure_minimal (fun x hx => by by_contra hh; exact hx (h.zero x hh)) (isClosed_tsupport v)

theorem Local.compact {w : Euc d → ℝ} (h : Local v w) (hc : HasCompactSupport v) :
    HasCompactSupport w :=
  (show IsCompact (tsupport v) from hc).of_isClosed_subset (isClosed_tsupport _) h.subset

theorem W_local (hv : v ∈ testFunctions U) : Local v (W v) := by
  refine ⟨(W_test hv).1.continuous, ?_⟩
  intro x hx
  have h : v x = 0 := not_ne_iff.mp fun hn => hx (subset_tsupport v hn)
  simp [W, h]

theorem kinetic_local (hv : v ∈ testFunctions U) : Local v (kinetic v) :=
  ⟨continuous_const.mul (grad_cont hv), fun x hx => by simp [kinetic, grad_zero hx]⟩

theorem variation_local (hv : v ∈ testFunctions U) (i : Fin d) :
    Local v (variation i v) := by
  refine ⟨(sq_cont (W_test hv) i).sqrt, fun x hx => ?_⟩
  have he : x ∉ tsupport (W v) := fun h => hx ((W_local hv).subset h)
  simp [variation, sq, grad_zero he, pd_zero he]

variable {P : Window n} {v w : Euc (n+1) → ℝ} {U : Set (Euc (n+1))}

theorem Local.slices (h : Local v w) (hc : P.Covers v)
    (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U) :
    Slices P.point P.b U w :=
  slices_of_compact hU P.hb (h.compact hv.2.1) h.cont (h.subset.trans hv.2.2)
    (fun x hx => (hc x (h.subset hx)).1)

theorem slice_integrable {w : Euc (n+1) → ℝ} (P : Window n) (t : ℝ)
    (hw : HasCompactSupport w) (hc : Continuous w) {g : Euc n → ℝ} (hg : Continuous g) :
    Integrable (fun y => w (P.point t y) * g y) :=
  compact_mul (compact_slice P.i (P.a+t) hw)
    (hc.comp (insert_smooth (k := 1) P.i (P.a+t)).continuous) hg

def gram (P : Window n) (F : Frame n m) (w : Euc (n+1) → ℝ) (t : ℝ) : Mat m :=
  Matrix.of fun j k => ∫ y, w (P.point t y) * (F.row y j * F.row y k)

def synth (F : Frame n m) (x : Vec m) (y : Euc n) := ∑ j, x j * F.row y j

structure Modes (F : Frame n m) : Prop where
  smooth : ∀ j, Smooth (fun y => F.row y j)
  laplace : ∀ j y, lap (fun z => F.row z j) y = (F.f j ^ 2 - 1) * F.row y j
  gradient : ∀ y g j, F.slope y g j = ∑ k, g k * pd k (fun z => F.row z j) y

def Contract (F : Frame n m) (χ : Euc n → ℝ) : Prop :=
  ∀ x : Vec m, (∫ y, (χ y * synth F x y) ^ 2) ≤ len2 x

theorem Modes.synth_smooth {F : Frame n m} (h : Modes F) (x : Vec m) :
    Smooth (synth F x) := by
  unfold synth
  exact ContDiff.sum (fun j _ => contDiff_const.mul (h.smooth j))

theorem gram_symm (P : Window n) (F : Frame n m) (w : Euc (n+1) → ℝ)
    (t : ℝ) (j k : Fin m) : gram P F w t j k = gram P F w t k j := by
  simp only [gram, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [mul_comm (F.row y j)])

theorem gram_form (P : Window n) {F : Frame n m} (h : Modes F)
    (hw : HasCompactSupport w) (hc : Continuous w) (t : ℝ) (x : Vec m) :
    form (gram P F w t) x = ∫ y, w (P.point t y) * synth F x y ^ 2 := by
  have hi (j k : Fin m) : Integrable
      (fun y => x k * (w (P.point t y) * (F.row y k * F.row y j)) * x j) :=
    ((slice_integrable P t hw hc ((h.smooth k).continuous.mul
      (h.smooth j).continuous)).const_mul _).mul_const _
  unfold form gram
  simp only [Matrix.of_apply, ← integral_const_mul, ← integral_mul_const]
  simp_rw [← integral_finsetSum _ (fun k _ => hi _ k)]
  rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [synth, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end Transverse
end Drum
end
