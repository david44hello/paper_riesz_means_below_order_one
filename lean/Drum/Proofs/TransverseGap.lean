-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseSlab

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

def testWave (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ)
    (u : ℝ → Euc m) (x : Euc (n+1)) := cut v x * waveSum P F u x

theorem testWave_eq (hp : P.Covers v) (F : Frame n m) (u : ℝ → Euc m) :
    (slice P F v).trial v u = testWave P F v u := by
  ext x
  change cut v x * (P.χ (drop P.i x) * waveSum P F u x) = _
  by_cases hx : x ∈ tsupport v
  · rw [(hp x hx).2, one_mul]; rfl
  · have he : v x = 0 := not_ne_iff.mp fun hn => hx (subset_tsupport _ hn)
    simp [testWave, cut, he]

theorem testWave_smooth (P : Window n) (h : Modes F) (hv : v ∈ testFunctions U)
    (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (testWave P F v u) :=
  ((cut_smooth hv).of_le (by simp)).mul (raw_smooth P h hu)

theorem testWave_supp (P : Window n) (F : Frame n m)
    (v : Euc (n+1) → ℝ) (u : ℝ → Euc m) : tsupport (testWave P F v u) ⊆ tsupport v := by
  apply closure_mono
  intro x hx
  exact fun he => hx (by simp [testWave, cut, show v x = 0 from he])

theorem wave_grad_int (P : Window n) (h : Modes F) (hv : v ∈ testFunctions U)
    (hu : ContDiff ℝ 1 u) (i : Fin (n+1)) : Integrable (fun x => pd i (testWave P F v u) x ^ 2) := by
  have ht : HasCompactSupport (testWave P F v u) :=
    mul_compact (cut_compact hv) _
  have hh : HasCompactSupport (pd i (testWave P F v u)) :=
    ht.fderiv_apply ℝ (EuclideanSpace.single i 1)
  exact (show Continuous (fun x => pd i (testWave P F v u) x ^ 2) from
    (pd_c1 (testWave_smooth P h hv hu) i).pow 2).integrable_of_hasCompactSupport
    (hh.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))

def gap (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ) (u : ℝ → Euc m) (x : Euc (n+1)) :=
  CountSlice.axialGap (c * v x) (trialMap P F (deriv u) x) (c * pd P.i v x * trialMap P F u x)

theorem gap_eq (hp : P.Covers v) (h : Modes F) (hv : v ∈ testFunctions U)
    (hu : ContDiff ℝ 1 u) (x : Euc (n+1)) :
    gap P F v u x = pd P.i (testWave P F v u) x ^ 2 -
      (trialMap P F (deriv u) x) ^ 2 - squareEnergy v (waveSum P F u) P.i x := by
  have he : pd P.i (testWave P F v u) x =
      pd P.i (cut v) x * waveSum P F u x + cut v x * pd P.i (waveSum P F u) x :=
    pd_mul _ ((cut_smooth hv).differentiable (by simp)) (raw_smooth P h hu).differentiable_one _
  rw [he, cut_pd hv, wave_axial P h hu, gap, CountSlice.axialGap, squareEnergy]
  by_cases hx : x ∈ tsupport v
  · simp only [trialMap, LinearMap.coe_mk, AddHom.coe_mk, (hp _ hx).2, one_mul, cut]
    ring
  · have he : v x = 0 := not_ne_iff.mp fun hn => hx (subset_tsupport _ hn)
    simp [trialMap, cut, pd_zero hx, he]

theorem axial_energy (hp : P.Covers v) (hv : v ∈ testFunctions U) (h : Modes F)
    (hf : Contract F P.χ) (hu : ContDiff ℝ 1 u) :
    mass (pd P.i (testWave P F v u)) ≤ (∫ x, squareEnergy v (waveSum P F u) P.i x) +
      (∫ t in (0 : ℝ)..P.b, ‖deriv u t‖ ^ 2) + ∫ x in slab P, gap P F v u x := by
  have ha := trialMap_bound h hf (hu.continuous_deriv (by simp))
  have he := wave_grad_int P h hv hu P.i
  have hs := square_int hv (raw_smooth P h hu) P.i
  have hd := trialMap_int P h (hu.continuous_deriv (by simp))
  have hg : (∫ x in slab P, gap P F v u x) =
      mass (pd P.i (testWave P F v u)) - (∫ x in slab P, trialMap P F (deriv u) x ^ 2) -
      ∫ x, squareEnergy v (waveSum P F u) P.i x := by
    simp_rw [gap_eq hp h hv hu]
    erw [integral_sub (he.integrableOn.sub hd) hs.integrableOn, integral_sub he.integrableOn hd]
    have hh : (∫ x in slab P, pd P.i (testWave P F v u) x ^ 2) = mass (pd P.i (testWave P F v u)) := by
      apply support_integral (slab_meas P)
      intro x hx
      by_contra hn
      exact hx (by rw [pd_zero (fun hh => hn (slab_covers hp (testWave_supp P F v u hh)))]; norm_num)
    have hi : (∫ x in slab P, squareEnergy v (waveSum P F u) P.i x) =
        ∫ x, squareEnergy v (waveSum P F u) P.i x := by
      apply support_integral (slab_meas P)
      intro x hx
      by_contra hn
      exact hx (by simp [squareEnergy, pd_zero (fun hh => hn (slab_covers hp hh))])
    rw [hh, hi]
  linarith only [ha, hg]

end Transverse
end Drum
end
