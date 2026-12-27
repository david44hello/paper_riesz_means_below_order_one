-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib
public import Drum.Proofs.Subunit

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Drum

set_option autoImplicit false

/-!
## The one-dimensional closed counting function

The interval argument in Sections 6 and 8 applies to arbitrary open
subsets of the line of finite positive measure. The only background
input below is the classical decomposition into interval components
and the Dirichlet spectrum of their orthogonal direct sum.
-/

/-- The number of positive Dirichlet modes of an interval of length
`ℓ` whose eigenvalues are at most `E`. The mode at equality is included. -/
def intervalModeCount (ℓ E : ℝ) : ℕ :=
  Set.ncard {m : ℕ | 1 ≤ m ∧ (Real.pi * (m : ℝ) / ℓ) ^ 2 ≤ E}

/-- Cited classical background for the one-dimensional Dirichlet Laplacian.

The components of `U` are disjoint bounded open intervals with left
endpoints `a j` and positive lengths `len j`. Their lengths sum to
the Lebesgue measure of `U`. A subset of `ℕ` indexes the components
so that finite and infinite decompositions are both allowed.

The Dirichlet operator is the orthogonal direct sum of the component
operators. On component `j` its simple eigenvalues are
`(π m / len j)^2` for positive integers `m`. Thus the closed counts
add with multiplicity, including coincident eigenvalues on different
components.

The spectral identity uses the variational count from `Drum.Defs.Core`.
No estimate on the component counts is included in this input. -/
def IntervalDirichletDirectSum : Prop :=
  ∀ U : Set (Euc 1), IsFiniteVolOpen U →
    ∃ (J : Set ℕ) (a len : J → ℝ),
      (∀ j : J, 0 < len j) ∧
      (∀ i j : J, i ≠ j →
        Disjoint (Set.Ioo (a i) (a i + len i))
          (Set.Ioo (a j) (a j + len j))) ∧
      U = (⋃ j : J, {x : Euc 1 | x 0 ∈ Set.Ioo (a j) (a j + len j)}) ∧
      HasSum len (vol U) ∧
      ∀ E : ℝ, 0 < E →
        HasSum (fun j : J =>
          (Set.ncard {m : ℕ |
            1 ≤ m ∧ (Real.pi * (m : ℝ) / len j) ^ 2 ≤ E} : ℝ))
          (dirichletCount U E : ℝ)

/-! ### Evaluation of the one-dimensional Weyl constant -/

private lemma ic1_sqrt_four_pi :
    Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma ic1_gamma_three_halves :
    Real.Gamma (1 + 1 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  rw [add_comm (1 : ℝ) (1 / 2),
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
    Real.Gamma_one_half_eq]

/-- The semiclassical counting constant on the line is `1 / π`. -/
theorem weylConst_zero_one : weylConst 0 1 = 1 / Real.pi := by
  have hd : Real.sqrt (4 * Real.pi) * Real.Gamma (1 + 1 / 2) =
      Real.pi := by
    rw [ic1_sqrt_four_pi, ic1_gamma_three_halves]
    calc
      _ = Real.sqrt Real.pi ^ 2 := by ring
      _ = Real.pi := Real.sq_sqrt Real.pi_pos.le
  unfold weylConst
  rw [Nat.cast_one, add_zero, Real.Gamma_one, ← Real.sqrt_eq_rpow, hd]

/-! ### The exact count on a single component -/

private lemma ic1_mode_iff {ℓ E : ℝ} (hℓ : 0 < ℓ) (hE : 0 ≤ E)
    (m : ℕ) :
    (Real.pi * (m : ℝ) / ℓ) ^ 2 ≤ E ↔
      (m : ℝ) ≤ Real.sqrt E / Real.pi * ℓ := by
  have hm : 0 ≤ Real.pi * (m : ℝ) / ℓ := by positivity
  have hs : (Real.pi * (m : ℝ) / ℓ) ^ 2 ≤ E ↔
      Real.pi * (m : ℝ) / ℓ ≤ Real.sqrt E := by
    constructor
    · intro h
      exact le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt hE).symm)
        (Real.sqrt_nonneg E)
    · intro h
      exact (pow_le_pow_left₀ hm h 2).trans_eq (Real.sq_sqrt hE)
  rw [hs, div_le_iff₀ hℓ, div_mul_eq_mul_div,
    le_div_iff₀ Real.pi_pos, mul_comm Real.pi]

/-- The admitted modes form a finite initial interval of the positive
integers. This also identifies the empty set when the cutoff is below
the first eigenvalue. -/
theorem intervalModes_eq_Icc {ℓ E : ℝ} (hℓ : 0 < ℓ) (hE : 0 ≤ E) :
    {m : ℕ | 1 ≤ m ∧ (Real.pi * (m : ℝ) / ℓ) ^ 2 ≤ E} =
      (Finset.Icc 1 ⌊Real.sqrt E / Real.pi * ℓ⌋₊ : Set ℕ) := by
  have hx : 0 ≤ Real.sqrt E / Real.pi * ℓ := by positivity
  ext m
  change (1 ≤ m ∧ (Real.pi * (m : ℝ) / ℓ) ^ 2 ≤ E) ↔
    m ∈ Finset.Icc 1 ⌊Real.sqrt E / Real.pi * ℓ⌋₊
  rw [Finset.mem_Icc, ic1_mode_iff hℓ hE, Nat.le_floor_iff hx]

/-- Exact floor formula for the closed Dirichlet count of one interval. -/
theorem intervalModeCount_eq_floor {ℓ E : ℝ} (hℓ : 0 < ℓ) (hE : 0 ≤ E) :
    intervalModeCount ℓ E = ⌊Real.sqrt E / Real.pi * ℓ⌋₊ := by
  unfold intervalModeCount
  rw [intervalModes_eq_Icc hℓ hE, Set.ncard_coe_finset,
    Nat.card_Icc] <;> omega

/-- In particular the `m`-th mode is counted at its own eigenvalue. -/
theorem intervalModeCount_at_mode {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    intervalModeCount ℓ ((Real.pi * (m : ℝ) / ℓ) ^ 2) = m := by
  have hp := Real.pi_pos
  have hc : Real.pi * (m : ℝ) / ℓ / Real.pi * ℓ = (m : ℝ) := by
    field_simp <;> ring
  rw [intervalModeCount_eq_floor hℓ (sq_nonneg _),
    Real.sqrt_sq (by positivity), hc] <;> simp

/-- The elementary upper bound follows by dropping the floor. -/
theorem intervalModeCount_le {ℓ E : ℝ} (hℓ : 0 < ℓ) (hE : 0 ≤ E) :
    (intervalModeCount ℓ E : ℝ) ≤ Real.sqrt E / Real.pi * ℓ := by
  rw [intervalModeCount_eq_floor hℓ hE]
  exact Nat.floor_le (by positivity)

/-- The error for a single interval belongs to `[0,1)`, including
zero error when the energy coincides with a mode. -/
theorem intervalModeCount_remainder {ℓ E : ℝ} (hℓ : 0 < ℓ) (hE : 0 ≤ E) :
    Real.sqrt E / Real.pi * ℓ - (intervalModeCount ℓ E : ℝ) ∈
      Set.Ico (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (intervalModeCount_le hℓ hE), ?_⟩
  rw [intervalModeCount_eq_floor hℓ hE]
  linarith [Nat.lt_floor_add_one (Real.sqrt E / Real.pi * ℓ)]

/-! ### Summing over the components -/

/-- In dimension one the leading term in the unnormalized count gap
is the total length times `√E / π`. -/
theorem intervalCount_gap_eq (U : Set (Euc 1)) (E : ℝ) :
    countGap U E =
      Real.sqrt E / Real.pi * vol U - (dirichletCount U E : ℝ) := by
  unfold countGap
  rw [weylConst_zero_one, Nat.cast_one, ← Real.sqrt_eq_rpow]
  ring

/-- Our interval calculation also gives an exact series for the gap.
Both series converge by the volume and direct sum identities. -/
theorem intervalCount_floor_series (hI : IntervalDirichletDirectSum)
    {U : Set (Euc 1)} (hU : IsFiniteVolOpen U) :
    ∃ (J : Set ℕ) (len : J → ℝ),
      (∀ j : J, 0 < len j) ∧ HasSum len (vol U) ∧
      ∀ E : ℝ, 0 < E →
        HasSum (fun j : J => (⌊Real.sqrt E / Real.pi * len j⌋₊ : ℝ))
          (dirichletCount U E : ℝ) ∧
        HasSum (fun j : J => Real.sqrt E / Real.pi * len j -
          (⌊Real.sqrt E / Real.pi * len j⌋₊ : ℝ)) (countGap U E) := by
  obtain ⟨J, a, len, hlen, _, _, hvol, hspec⟩ := hI U hU
  refine ⟨J, len, hlen, hvol, ?_⟩
  intro E hE
  have hc : HasSum (fun j : J => (intervalModeCount (len j) E : ℝ))
      (dirichletCount U E : ℝ) := hspec E hE
  have hf : (fun j : J => (intervalModeCount (len j) E : ℝ)) =
      (fun j : J => (⌊Real.sqrt E / Real.pi * len j⌋₊ : ℝ)) := by
    funext j
    rw [intervalModeCount_eq_floor (hlen j) hE.le]
  rw [hf] at hc
  refine ⟨hc, ?_⟩
  rw [intervalCount_gap_eq]
  exact (hvol.mul_left (Real.sqrt E / Real.pi)).sub hc

/-- Our counting estimate for an arbitrary finite-volume open subset
of the line. Comparison of the two convergent series incurs no error
depending on the number of components. -/
theorem dirichletCount_interval_le (hI : IntervalDirichletDirectSum)
    {U : Set (Euc 1)} (hU : IsFiniteVolOpen U) {E : ℝ} (hE : 0 < E) :
    (dirichletCount U E : ℝ) ≤ 1 / Real.pi * vol U * Real.sqrt E := by
  obtain ⟨J, a, len, hlen, _, _, hvol, hspec⟩ := hI U hU
  have hc : HasSum (fun j : J => (intervalModeCount (len j) E : ℝ))
      (dirichletCount U E : ℝ) := hspec E hE
  calc
    (dirichletCount U E : ℝ) ≤ Real.sqrt E / Real.pi * vol U := by
      refine hasSum_le ?_ hc (hvol.mul_left (Real.sqrt E / Real.pi))
      intro j
      exact intervalModeCount_le (hlen j) hE.le
    _ = 1 / Real.pi * vol U * Real.sqrt E := by ring

/-- Section 6, dimension one. Interval counting gives the nonnegative
closed count gap required by `interval_below` in `Drum.Proofs.Subunit`.
The sole input is the classical interval decomposition and spectrum. -/
theorem intervalCount_proof (hI : IntervalDirichletDirectSum) :
    IntervalCount := by
  intro U hU E hE
  unfold countGap
  rw [sub_nonneg, weylConst_zero_one, Nat.cast_one, ← Real.sqrt_eq_rpow]
  exact dirichletCount_interval_le hI hU hE

/-- Section 8, dimension one. This is precisely the interval hypothesis
of `signedBound_proof` in `Drum.Proofs.Sign`, obtained by specializing
the energy to the square of the frequency. -/
theorem signedBound_interval_of_intervalCount (hint : IntervalCount) :
    ∀ {U : Set (Euc 1)}, IsFiniteVolOpen U → ∀ {q : ℝ}, 0 < q →
      (dirichletCount U (q ^ 2) : ℝ) ≤ weylConst 0 1 * vol U * q := by
  intro U hU q hq
  have h := hint U hU (q ^ 2) (sq_pos_of_pos hq)
  unfold countGap at h
  rw [sub_nonneg, Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hq.le] at h
  exact h

/-! ### An infinite nonzero example -/

/-- Take lengths `π, π/2, π/4, ...`. Their sum is `2π`. At energy one
the first component contributes exactly its first mode and every
subsequent component contributes zero. The total closed count is one. -/
theorem intervalCount_geometric_example :
    let len : ℕ → ℝ := fun j => Real.pi * (1 / 2 : ℝ) ^ j
    (∀ j : ℕ, 0 < len j) ∧
    HasSum len (2 * Real.pi) ∧
    (∀ j : ℕ, intervalModeCount (len j) 1 = if j = 0 then 1 else 0) ∧
    HasSum (fun j : ℕ => (intervalModeCount (len j) 1 : ℝ)) 1 := by
  intro len
  have hpos (j : ℕ) : 0 < len j := by
    unfold len
    positivity
  have hgeo : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) (2 : ℝ) := by
    convert hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1 <;> norm_num
  have hvol : HasSum len (2 * Real.pi) := by
    rw [mul_comm (2 : ℝ) Real.pi]
    exact hgeo.mul_left Real.pi
  have hpow (j : ℕ) : (1 / 2 : ℝ) ^ j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      linarith
  have hm (j : ℕ) :
      intervalModeCount (len j) 1 = if j = 0 then 1 else 0 := by
    have hc : 1 / Real.pi * len j = (1 / 2 : ℝ) ^ j := by
      dsimp only [len]
      rw [← mul_assoc, one_div, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
    rw [intervalModeCount_eq_floor (hpos j) zero_le_one, Real.sqrt_one, hc]
    cases j with
    | zero => simp
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      have ht : (1 / 2 : ℝ) ^ (n + 1) < 1 := by
        rw [pow_succ]
        linarith [hpow n]
      have hf : (⌊(1 / 2 : ℝ) ^ (n + 1)⌋₊ : ℝ) < 1 :=
        (Nat.floor_le (by positivity)).trans_lt ht
      have hn : ⌊(1 / 2 : ℝ) ^ (n + 1)⌋₊ < 1 := by
        exact_mod_cast hf
      exact Nat.lt_one_iff.mp hn
  refine ⟨hpos, hvol, hm, ?_⟩
  let f : ℕ → ℝ := fun j => (intervalModeCount (len j) 1 : ℝ)
  have hf : HasSum f (∑ j ∈ ({0} : Finset ℕ), f j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hj' : j ≠ 0 := by simpa using hj
    simp [f, hm, hj']
  have hf0 : f 0 = 1 := by simp [f, hm]
  rw [Finset.sum_singleton, hf0] at hf
  exact hf

end Drum
end
