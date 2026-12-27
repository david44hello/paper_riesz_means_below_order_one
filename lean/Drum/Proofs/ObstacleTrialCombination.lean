-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialRecovery

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {t : ℝ}

/-! Recovery in the form norm for a finite sum of modes. -/

variable {v : ℕ → Euc d → ℝ} {f g : Euc d → ℝ}

def mix (v : ℕ → Euc d → ℝ) (I : Finset ℕ) (c : ℕ → ℝ) (x : Euc d) :=
  ∑ i ∈ I, c i * v i x

theorem Modes.mix_lp (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ) :
    MemLp (mix v I c) 2 := by
  induction I using Finset.induction_on with
  | empty => rw [show mix v ∅ c = 0 by ext x; simp [mix]]; exact MemLp.zero
  | @insert j I hj ih =>
    have he : mix v (insert j I) c = c j • v j + mix v I c := by
      ext x; simp [mix, hj]
    rw [he]
    exact ((hv.lp j).const_smul _).add ih

theorem Modes.mix_ip (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ) (hf : MemLp f 2) :
    l2Inner (mix v I c) f = ∑ i ∈ I, c i * l2Inner (v i) f := by
  have hi (i : ℕ) (_ : i ∈ I) : Integrable (fun x => c i * (v i x * f x)) :=
    ((hv.lp i).integrable_mul hf).const_mul _
  simp only [l2Inner, mix, Finset.sum_mul, mul_assoc, integral_finsetSum I hi, integral_const_mul]

theorem Modes.mix_mass (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ) :
    mass (mix v I c) = ∑ i ∈ I, c i ^ 2 := by
  have he : mass (mix v I c) = l2Inner (mix v I c) (mix v I c) := by simp [mass, l2Inner, sq]
  rw [he, hv.mix_ip _ _ (hv.mix_lp _ _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← inner_eq (hv.lp j) (hv.mix_lp _ _), real_inner_comm, inner_eq, hv.mix_ip _ _ (hv.lp j)]
  simp [hv.orth, hj, sq]

/-- Difference of the energy from its supporting affine functional
at a finite spectral sum. -/
def remEnergy (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (I : Finset ℕ)
    (c : ℕ → ℝ) (f : Euc d → ℝ) :=
  energy f + ∑ i ∈ I, dirichletEig0 S i * (c i ^ 2 - 2 * c i * l2Inner (v i) f)

def err (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (I : Finset ℕ)
    (c : ℕ → ℝ) (f : Euc d → ℝ) :=
  mass (f - mix v I c) + remEnergy S v I c f

private theorem shifted (I : Finset ℕ) (c a p : ℕ → ℝ) {A : ℝ}
    (ha : HasSum (fun i => p i * a i ^ 2) A) :
    HasSum (fun i => p i * (a i - (if i ∈ I then c i else 0)) ^ 2)
      (A + ∑ i ∈ I, p i * (c i ^ 2 - 2 * c i * a i)) := by
  let g := fun i => if i ∈ I then p i * (c i ^ 2 - 2 * c i * a i) else 0
  have hg : HasSum g (∑ i ∈ I, g i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  have eq : (∑ i ∈ I, g i) = ∑ i ∈ I, p i * (c i ^ 2 - 2 * c i * a i) :=
    Finset.sum_congr rfl fun _ hi => ite_eq_left hi
  rw [← eq]
  refine (ha.add hg).congr_fun fun i => ?_
  simp only [g]
  split <;> ring

theorem Modes.rem_nonneg (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ)
    (hf : f ∈ testFunctions S) : 0 ≤ remEnergy S v I c f := by
  have h := shifted I c _ _ (hv.parseval f hf).2
  unfold remEnergy
  rw [← h.tsum_eq]
  exact tsum_nonneg fun i => mul_nonneg (dirichletEig0_nonneg _ _) (sq_nonneg _)

private theorem err_sum (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ)
    (hf : f ∈ testFunctions S) :
    HasSum (fun i => (1 + dirichletEig0 S i) *
      (l2Inner (v i) f - (if i ∈ I then c i else 0)) ^ 2) (err S v I c f) := by
  obtain ⟨hm, he⟩ := hv.parseval f hf
  have hmass : mass (f - mix v I c) = mass f +
      ∑ i ∈ I, (1:ℝ) * (c i ^ 2 - 2 * c i * l2Inner (v i) f) := by
    rw [← norm_sq_eq ((memTest hf).sub (hv.mix_lp I c)),
      MemLp.toLp_sub (memTest hf) (hv.mix_lp I c), norm_sub_sq_real, real_inner_comm,
      inner_eq, norm_sq_eq, norm_sq_eq, hv.mix_mass, hv.mix_ip _ _ (memTest hf)]
    simp only [one_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [err, hmass, remEnergy]
  simp only [add_mul]
  exact (shifted I c (fun i => l2Inner (v i) f) (fun _ => 1)
    (by simpa only [one_mul] using hm)).add (shifted I c _ _ he)


private theorem err_insert (hv : Modes S v) {I : Finset ℕ} {j : ℕ} (hj : j ∉ I)
    (c : ℕ → ℝ) (hf : f ∈ testFunctions S) (hg : g ∈ testFunctions S) :
    err S v (insert j I) c (f + g) ≤ 2 * err S v {j} c f + 2 * err S v I c g := by
  refine hasSum_le ?_ (err_sum hv _ _ ((testFunctions S).add_mem hf hg))
    (((err_sum hv {j} c hf).mul_left 2).add ((err_sum hv I c hg).mul_left 2))
  intro i
  have hi : l2Inner (v i) (f + g) = l2Inner (v i) f + l2Inner (v i) g := by
    rw [← inner_eq (hv.lp i) ((memTest hf).add (memTest hg)),
      MemLp.toLp_add (memTest hf) (memTest hg), inner_add_right, inner_eq, inner_eq]
  have he : (if i ∈ insert j I then c i else 0) =
      (if i ∈ ({j} : Finset ℕ) then c i else 0) + (if i ∈ I then c i else 0) := by
    by_cases h : i = j
    · subst i; simp [hj]
    simp [h]
  rw [hi, he]
  have h := mul_nonneg (add_nonneg zero_le_one (dirichletEig0_nonneg S i))
    (sq_nonneg ((l2Inner (v i) f - (if i ∈ ({j} : Finset ℕ) then c i else 0)) -
      (l2Inner (v i) g - (if i ∈ I then c i else 0))))
  linarith only [h]

private theorem err_one (hv : Modes S v) (j : ℕ) (c : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ f ∈ testFunctions S, err S v {j} c f ≤ ε := by
  obtain ⟨F, hf, hm, hE⟩ := hv.core j
  have hF : Converges F (v j) := ⟨fun n => memTest (hf n), hv.lp j, hm⟩
  have hi := (Converges.fixed (hv.lp j)).ip hF
  rw [hv.orth, ite_eq_left rfl] at hi
  have ht := (hm.const_mul (c j ^ 2)).add ((hE.const_mul (c j ^ 2)).add
    (((hi.const_mul (2 * c j * c j)).const_sub (c j ^ 2)).const_mul (dirichletEig0 S j)))
  have hz : c j ^ 2 * 0 + (c j ^ 2 * dirichletEig0 S j +
      dirichletEig0 S j * (c j ^ 2 - 2 * c j * c j * 1)) = 0 := by ring
  rw [hz] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨c j • F n, (testFunctions S).smul_mem _ (hf n), ?_⟩
  have hmix : mix v {j} c = c j • v j := by ext x; simp [mix]
  have hmass : mass (c j • (F n - v j)) = c j ^ 2 * mass (F n - v j) := by
    simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  have hip : l2Inner (v j) (c j • F n) = c j * l2Inner (v j) (F n) := by
    rw [← inner_eq (hv.lp j) ((memTest (hf n)).const_smul _),
      MemLp.toLp_const_smul _ (memTest (hf n)), real_inner_smul_right, inner_eq]
  rw [err, remEnergy, hmix, ← smul_sub, hmass, energy_mul (hf n), Finset.sum_singleton, hip]
  change c j ^ 2 * mass (F n - v j) + (c j ^ 2 * energy (F n) +
    dirichletEig0 S j * (c j ^ 2 - 2 * c j * c j * l2Inner (v j) (F n))) < ε at hn
  linarith only [hn]

theorem Modes.approx (hv : Modes S v) (I : Finset ℕ) (c : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ f ∈ testFunctions S, err S v I c f ≤ ε := by
  induction I using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0, (testFunctions S).zero_mem, ?_⟩
    simpa [err, remEnergy, mix, mass, energy, gradSq, pd] using he.le
  | @insert j I hj ih =>
    obtain ⟨f, hf, h₁⟩ := err_one hv j c (ε / 4) (by positivity)
    obtain ⟨g, hg, h₂⟩ := ih (ε / 4) (by positivity)
    exact ⟨f + g, (testFunctions S).add_mem hf hg, (err_insert hv hj c hf hg).trans
      (by linarith only [h₁, h₂])⟩

end ObstacleTrial
end Drum
end
