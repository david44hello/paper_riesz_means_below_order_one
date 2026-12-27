-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseAssembly

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {P : Window n} {v : Euc (n+1) → ℝ} {U : Set (Euc (n+1))}
    {F : Frame n m} {u : ℝ → Euc m}

theorem add_single_axis (i : Fin (n+1)) (x : Euc (n+1)) (r : ℝ) :
    x + r • EuclideanSpace.single i 1 = insert i (x i + r) (drop i x) := by
  ext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [EuclideanSpace.single]
  · simp [drop, EuclideanSpace.single, i.succAbove_ne]

theorem add_single_cross (i : Fin (n+1)) (x : Euc (n+1)) (j : Fin n) (r : ℝ) :
    x + r • EuclideanSpace.single (i.succAbove j) 1 =
      insert i (x i) (drop i x + r • EuclideanSpace.single j 1) := by
  rw [insert_add_single, insert_drop]

def coord (P : Window n) (x : Euc (n+1)) := x P.i - P.a

theorem coord_smooth (P : Window n) : Smooth (coord P) :=
  (EuclideanSpace.proj (𝕜 := ℝ) P.i).contDiff.sub contDiff_const

def familySum (P : Window n) (u : ℝ → Euc m) (g : Fin m → Euc n → ℝ) (x : Euc (n+1)) :=
  ∑ j, u (coord P x) j * g j (drop P.i x)

theorem family_smooth (P : Window n) (hu : ContDiff ℝ 1 u) {g : Fin m → Euc n → ℝ}
    (hg : ∀ j, Smooth (g j)) : ContDiff ℝ 1 (familySum P u g) := by
  unfold familySum
  apply ContDiff.sum
  intro j _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    (hu.comp ((coord_smooth P).of_le (by simp)))).mul
    (((hg j).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : WithTop ℕ∞))).comp (drop_smooth _))

theorem family_cross (P : Window n) (hu : ContDiff ℝ 1 u) {g : Fin m → Euc n → ℝ}
    (hg : ∀ j, Smooth (g j)) (k : Fin n) :
    pd (P.i.succAbove k) (familySum P u g) = familySum P u (fun j => pd k (g j)) := by
  ext x
  have h := pd_line (family_smooth P hu hg).differentiable_one (P.i.succAbove k) x
  simp only [familySum, coord, add_single_cross, insert_i, drop_insert] at h
  exact h.unique (HasDerivAt.fun_sum (fun j _ =>
    (pd_line ((hg j).differentiable (by simp)) k (drop P.i x)).const_mul _))

theorem wave_cross_smooth (P : Window n) (h : Modes F) (hu : ContDiff ℝ 1 u) (k : Fin n) :
    ContDiff ℝ 1 (pd (P.i.succAbove k) (waveSum P F u)) := by
  change ContDiff ℝ 1 (pd _ (familySum P u (fun j y => F.row y j)))
  rw [family_cross P hu h.smooth k]
  exact family_smooth _ hu (fun j => pd_smooth (h.smooth j) k)

def waveF2 (P : Window n) (F : Frame n m) (u : ℝ → Euc m) (x : Euc (n+1)) :=
  synth F (fun j => F.f j ^ 2 * u (coord P x) j) (drop P.i x)

theorem wave_lap (P : Window n) (h : Modes F) (hu : ContDiff ℝ 1 u) (x : Euc (n+1)) :
    (∑ k, pd (P.i.succAbove k) (pd (P.i.succAbove k) (waveSum P F u)) x) =
      waveF2 P F u x - waveSum P F u x := by
  have he (k : Fin n) : pd (P.i.succAbove k) (pd (P.i.succAbove k) (waveSum P F u)) =
      familySum P u (fun j => pd k (pd k (fun y => F.row y j))) := by
    change pd _ (pd _ (familySum P u (fun j y => F.row y j))) = _
    rw [family_cross P hu h.smooth k, family_cross P hu (fun j => pd_smooth (h.smooth j) k) k]
  simp_rw [he]
  unfold familySum waveF2 waveSum synth
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have hl := h.laplace j (drop P.i x)
  unfold lap at hl
  rw [hl]; unfold coord; ring

theorem wave_axial (P : Window n) (h : Modes F) (hu : ContDiff ℝ 1 u) (x : Euc (n+1)) :
    pd P.i (waveSum P F u) x = waveSum P F (deriv u) x := by
  have h1 := pd_line (raw_smooth P h hu).differentiable_one P.i x
  simp only [waveSum, synth, add_single_axis, insert_i, drop_insert] at h1
  apply h1.unique
  apply HasDerivAt.fun_sum
  intro j _
  have hd : HasDerivAt (fun r => x P.i + r - P.a) 1 (0 : ℝ) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (x P.i)).sub_const P.a)
  have hu' : HasDerivAt (fun r => u (x P.i + r - P.a)) (deriv u (x P.i - P.a)) (0 : ℝ) := by
    have he := (hu.differentiable_one (x P.i + 0 - P.a)).hasDerivAt.scomp 0 hd
    simp only [add_zero, one_smul, Function.comp_def] at he
    exact he
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hu').mul_const _

end Transverse
end Drum
end
