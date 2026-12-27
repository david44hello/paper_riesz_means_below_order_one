-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseGap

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

theorem potential_decomposition (P : Window n) (h : Modes F)
    (hu : ContDiff ℝ 1 u) (v : Euc (n+1) → ℝ) (x : Euc (n+1)) :
    potential P F v u x =
      ((∑ j, term v (waveSum P F u) (P.i.succAbove j) x) + testWave P F v u x ^ 2) -
      ∑ i, squareEnergy v (waveSum P F u) i x := by
  have he : (∑ i, squareEnergy v (waveSum P F u) i x) =
      kinetic v x * waveSum P F u x ^ 2 := by
    unfold squareEnergy kinetic gradSq
    simp only [mul_pow, Finset.mul_sum, Finset.sum_mul]
  rw [he, potential]
  unfold term
  rw [← Finset.mul_sum, wave_lap P h hu]
  unfold testWave W cut
  ring

theorem potential_integral (P : Window n) (hv : v ∈ testFunctions U) (h : Modes F)
    (hu : ContDiff ℝ 1 u) :
    (∫ x, potential P F v u x) =
      ((∑ j, ∫ x, term v (waveSum P F u) (P.i.succAbove j) x) + mass (testWave P F v u)) -
      ∑ i, ∫ x, squareEnergy v (waveSum P F u) i x := by
  have hm (j : Fin n) : Integrable (term v (waveSum P F u) (P.i.succAbove j)) :=
    mixed_int hv (raw_smooth P h hu) _ (wave_cross_smooth P h hu j)
  have hs := square_int hv (raw_smooth P h hu)
  have hc : HasCompactSupport (testWave P F v u) := mul_compact (cut_compact hv) _
  have ht : Integrable (fun x => testWave P F v u x ^ 2) :=
    (show Continuous (fun x => testWave P F v u x ^ 2) from
      (testWave_smooth P h hv hu).continuous.pow 2).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
  have hi : Integrable (fun x => ∑ j, term v (waveSum P F u) (P.i.succAbove j) x) :=
    integrable_finsetSum _ fun j _ => hm j
  have hj : Integrable (fun x => ∑ i, squareEnergy v (waveSum P F u) i x) :=
    integrable_finsetSum _ fun i _ => hs i
  simp_rw [potential_decomposition P h hu v]
  erw [← integral_finsetSum _ (fun j _ => hm j), ← integral_finsetSum _ (fun i _ => hs i),
    mass, ← integral_add hi ht, ← integral_sub (hi.add ht) hj]
  rfl

theorem trial_bound (hp : P.Covers v) (hv : v ∈ testFunctions U)
    (h : Modes F) (hF : Contract F P.χ) : TrialBound P F v := by
  intro u hu
  have he : energy (testWave P F v u) = ∑ i, mass (pd i (testWave P F v u)) := by
    unfold energy gradSq mass
    rw [integral_finsetSum _ (fun j _ => wave_grad_int P h hv hu j)]
  have ha := axial_energy hp hv h hF hu
  have hx : (∑ j, mass (pd (P.i.succAbove j) (testWave P F v u))) ≤
      (∑ j, ∫ x, squareEnergy v (waveSum P F u) (P.i.succAbove j) x) -
      ∑ j, ∫ x, term v (waveSum P F u) (P.i.succAbove j) x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => cross_energy hv (raw_smooth P h hu) _ (wave_cross_smooth P h hu j)
  rw [testWave_eq hp, he, Fin.sum_univ_succAbove _ P.i, freeForm_eq hp hv h hu,
    potential_integral P hv h hu, Fin.sum_univ_succAbove
      (fun i => ∫ x, squareEnergy v (waveSum P F u) i x) P.i]
  change _ ≤ _ + ∫ x in slab P, gap P F v u x
  linarith only [ha, hx]

theorem fourier_of_modes (h : ModeInput) : TransverseFourierInput :=
  fourier_of_finite (finite_of_modes h (by intro n m P U v F hp hv hF hc; exact trial_bound hp hv hF hc))

end Transverse
end Drum
end
