-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialLimits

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

/-! Core Parseval already forces smooth recovery and orthogonality
for the min–max spectrum. At the end of an eigenvalue block, the map
from a near-minimizing subspace to its low coefficients is bijective.
A coordinate vector then gives a test with small mass and energy tail. -/

/-- Definitionally the two identities and normalization in
`Drum.Trial.Expansion`, without the projection imports. -/
def Expansion (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) : Prop :=
  (∀ j, MemLp (v j) 2 ∧ mass (v j) = 1) ∧
  ∀ f ∈ testFunctions S,
    HasSum (fun j => l2Inner (v j) f ^ 2) (mass f) ∧
    HasSum (fun j => dirichletEig0 S j * l2Inner (v j) f ^ 2) (energy f)

variable {v : ℕ → Euc d → ℝ} {f : Euc d → ℝ} {k j : ℕ} {r : ℝ}

private def levels (S : Set (Euc d)) (k : ℕ) : Set ℝ :=
  {m | ∃ V : Submodule ℝ (Euc d → ℝ), V ≤ testFunctions S ∧ Module.finrank ℝ V = k + 1 ∧
    ∀ u ∈ V, energy u ≤ m * mass u}

/-- Nonemptiness at arbitrarily high rank follows from divergence and
the empty-infimum convention. Restrict a basis to get the desired rank. -/
private theorem levels_nonempty (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (k : ℕ) :
    (levels S k).Nonempty := by
  obtain ⟨l, hkl, hl⟩ := ((eventually_ge_atTop k).and
    (tendsto_atTop.mp (dirichletEig0_tendsto_atTop hd hS) 1)).exists
  have hne : (levels S l).Nonempty := by
    by_contra hem
    change 1 ≤ sInf (levels S l) at hl
    norm_num [Set.not_nonempty_iff_eq_empty.mp hem] at hl
  obtain ⟨m, V, hle, hdim, hbd⟩ := hne
  let _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  let B := Module.finBasisOfFinrankEq ℝ V hdim
  let e : Fin (k + 1) → Fin (l + 1) := fun i => ⟨i.val, by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (by simpa [e] using congrArg Fin.val h)
  let a : Fin (k + 1) → Euc d → ℝ := fun i => (B (e i)).val
  have ha : LinearIndependent ℝ a :=
    (B.linearIndependent.comp e he).map' V.subtype (Submodule.ker_subtype V)
  let W := Submodule.span ℝ (Set.range a)
  have hW : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (B (e i)).property)
  refine ⟨m, W, hW.trans hle, ?_, fun u hu => hbd u (hW hu)⟩
  rw [show W = Submodule.span ℝ (Set.range a) from rfl, finrank_span_eq_card ha,
    Fintype.card_fin]

private theorem mass_pos (hf : f ∈ testFunctions S) (hn : f ≠ 0) : 0 < mass f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  have hc : Continuous (fun x => f x ^ 2) := hf.1.continuous.pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hf.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

private theorem gap (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (j : ℕ) :
    ∃ k, j ≤ k ∧ dirichletEig0 S k ≤ dirichletEig0 S j ∧
      dirichletEig0 S j < dirichletEig0 S (k + 1) := by
  let m := dirichletCount S (dirichletEig0 S j)
  have hj : j + 1 ≤ m := (le_dirichletCount_iff_eig_le hd hS (by omega)).mpr
    (by simp [dirichletEig])
  refine ⟨m - 1, by omega, (le_dirichletCount_iff_eig_le hd hS (by omega : 1 ≤ m)).mp le_rfl, ?_⟩
  have hh := (dirichletCount_lt_iff_lt_eig hd hS (E := dirichletEig0 S j)
    (n := m + 1) (by omega)).mp (Nat.lt_succ_self m)
  simpa only [dirichletEig, Nat.add_sub_cancel, Nat.sub_add_cancel (by omega : 1 ≤ m)] using hh

private theorem mono (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) : Monotone (dirichletEig0 S) := by
  apply dirichletEig0_mono hd hS.1
  by_contra he
  have hp := hS.2.1
  simp [Set.not_nonempty_iff_eq_empty.mp he] at hp

private theorem pick (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (hv : Expansion S v)
    (hr : dirichletEig0 S k < r) (hr' : r < dirichletEig0 S (k + 1)) :
    ∃ f ∈ testFunctions S, energy f ≤ r * mass f ∧
      ∀ i ≤ k, l2Inner (v i) f = if i = j then 1 else 0 := by
  obtain ⟨m, ⟨V, hsub, hdim, hbd⟩, hm⟩ := exists_lt_of_csInf_lt (levels_nonempty hd hS k) hr
  let _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  have hLp (f : V) := memTest (hsub f.2)
  let A : V →ₗ[ℝ] (Fin (k + 1) → ℝ) := {
    toFun := fun f i => l2Inner (v i.val) f.val
    map_add' := by
      intro f g
      funext i
      change l2Inner (v i.val) (f.val + g.val) = l2Inner (v i.val) f.val + l2Inner (v i.val) g.val
      rw [← inner_eq (hv.1 i).1 ((hLp f).add (hLp g)), MemLp.toLp_add (hLp f) (hLp g), inner_add_right,
        inner_eq, inner_eq]
    map_smul' := by
      intro c f
      funext i
      change l2Inner (v i.val) (c • f.val) = c * l2Inner (v i.val) f.val
      rw [← inner_eq (hv.1 i).1 ((hLp f).const_smul c), MemLp.toLp_const_smul c (hLp f),
        real_inner_smul_right, inner_eq] }
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro f hf
    by_contra hne
    have hp := mass_pos (hsub f.2) (fun h => hne (Subtype.ext h))
    obtain ⟨ha, hb⟩ := hv.2 _ (hsub f.2)
    have hle : dirichletEig0 S (k+1) * mass f.val ≤ energy f.val := by
      refine hasSum_le ?_ (ha.mul_left _) hb
      intro i
      by_cases hi : i ≤ k
      · have hz : l2Inner (v i) f.val = 0 := congrFun hf ⟨i, by omega⟩
        simp [hz]
      exact mul_le_mul_of_nonneg_right (mono hd hS (by omega)) (sq_nonneg _)
    exact not_lt.mpr (hle.trans (hbd _ f.2)) (mul_lt_mul_of_pos_right (hm.trans hr') hp)
  have hsurj : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdim]
    simp
  obtain ⟨f, hf⟩ := hsurj fun i => if i.val = j then 1 else 0
  refine ⟨f.val, hsub f.2, (hbd _ f.2).trans (mul_le_mul_of_nonneg_right hm.le
    (integral_nonneg fun x => sq_nonneg _)), fun i hi => ?_⟩
  exact congrFun hf ⟨i, by omega⟩


private theorem approximant (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (hv : Expansion S v)
    (hj : j ≤ k) (hk : dirichletEig0 S k ≤ dirichletEig0 S j)
    (hg : dirichletEig0 S j < dirichletEig0 S (k+1)) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ testFunctions S,
      mass (f - v j) ≤ ε ∧ dirichletEig0 S j ≤ energy f ∧
      energy f ≤ dirichletEig0 S j + dirichletEig0 S (k+1) * ε := by
  let a := dirichletEig0 S j
  let b := dirichletEig0 S (k+1)
  let r := (a + b * ε) / (1 + ε)
  have hab : a < b := hg
  have har : a < r := by
    exact (lt_div_iff₀ (by positivity : 0 < 1 + ε)).mpr (by nlinarith)
  have hrb : r < b := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨f, hf, hr, hlow⟩ := pick (j := j) hd hS hv (hk.trans_lt har) hrb
  have hj' : l2Inner (v j) f = 1 := by simpa using hlow j hj
  have hm : mass (f - v j) = mass f - 1 := by
    rw [← norm_sq_eq ((memTest hf).sub (hv.1 j).1), MemLp.toLp_sub (memTest hf) (hv.1 j).1,
      norm_sub_sq_real, real_inner_comm, inner_eq, norm_sq_eq, norm_sq_eq, hj', (hv.1 j).2]
    ring
  obtain ⟨hmass, henergy⟩ := hv.2 f hf
  have helo : a ≤ energy f := by
    have h := henergy.summable.sum_le_tsum {j}
      (fun i _ => mul_nonneg (dirichletEig0_nonneg S i) (sq_nonneg _))
    simpa [henergy.tsum_eq, hj', a] using h
  let q : ℕ → ℝ := fun i => if i = j then b - a else 0
  have hsum : HasSum q (b - a) := by
    have h : HasSum q (∑ i ∈ ({j} : Finset ℕ), q i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (mt Finset.mem_singleton.mpr hi)
    simpa [q] using h
  have hle : b * mass f ≤ energy f + (b - a) := by
    refine hasSum_le ?_ (hmass.mul_left b) (henergy.add hsum)
    intro i
    by_cases hi : i = j
    · subst i
      simp [q, hj', a]
    simp only [q, ite_eq_right hi, add_zero]
    by_cases hil : i ≤ k
    · simp [hlow i hil, hi]
    exact mul_le_mul_of_nonneg_right (mono hd hS (by omega : k + 1 ≤ i)) (sq_nonneg _)
  have hbound : mass f ≤ 1 + ε := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hrb)
    have hreq : r * (1 + ε) = a + b * ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hr, hle, hreq]
  refine ⟨f, hf, by rw [hm]; linarith, helo, hr.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hbound ((dirichletEig0_nonneg S j).trans har.le)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem Expansion.core (hv : Expansion S v) (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (j : ℕ) :
    ∃ f : ℕ → Euc d → ℝ, (∀ n, f n ∈ testFunctions S) ∧
      Tendsto (fun n => mass (f n - v j)) atTop (𝓝 0) ∧
      Tendsto (fun n => energy (f n)) atTop (𝓝 (dirichletEig0 S j)) := by
  obtain ⟨k, hj, hk, hg⟩ := gap hd hS j
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hm hl hu using fun n => approximant hd hS hv hj hk hg
    (show 0 < ε n by unfold ε; positivity)
  refine ⟨f, hf, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => sq_nonneg _) hm, ?_⟩
  have ht' := (ht.const_mul (dirichletEig0 S (k+1))).const_add (dirichletEig0 S j)
  rw [mul_zero, add_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' hl hu

theorem Expansion.modes (hv : Expansion S v) (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) :
    Modes S v := by
  refine ⟨fun j => (hv.1 j).1, ?_, hv.2, hv.core hd hS⟩
  intro i j
  by_cases hij : i = j
  · subst i
    simpa only [ite_true, l2Inner, mass, sq] using (hv.1 j).2
  rw [ite_eq_right hij]
  obtain ⟨F, hf, hm, _⟩ := hv.core hd hS j
  have hlim : Converges F (v j) := ⟨fun n => memTest (hf n), (hv.1 j).1, hm⟩
  have hi := ((Converges.fixed (hv.1 i).1).ip hlim).pow 2
  have hj := ((Converges.fixed (hv.1 j).1).ip hlim).pow 2
  have hle := le_of_tendsto_of_tendsto' (hi.add hj) hlim.norm fun n => by
    have h := (hv.2 _ (hf n)).1
    have h' := h.summable.sum_le_tsum {i,j} (fun _ _ => sq_nonneg _)
    rw [h.tsum_eq, Finset.sum_pair hij] at h'
    exact h'
  have hj' : l2Inner (v j) (v j) = 1 := by simpa only [l2Inner, mass, sq] using (hv.1 j).2
  rw [hj', (hv.1 j).2] at hle
  nlinarith

end ObstacleTrial
end Drum
end
