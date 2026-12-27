-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Obstacle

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

/-! The external spectral data are on a single open set. Everything
involving the obstacle, the cutoff or an energy threshold is derived. -/

/-- Real Dirichlet modes, zero extended, with Parseval identities on the
smooth core and core recovery for each mode in norm and energy. -/
structure Modes (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) : Prop where
  lp : ∀ j, MemLp (v j) 2
  orth : ∀ i j, l2Inner (v i) (v j) = if i = j then 1 else 0
  parseval : ∀ f ∈ testFunctions S,
    HasSum (fun j => l2Inner (v j) f ^ 2) (mass f) ∧
    HasSum (fun j => dirichletEig0 S j * l2Inner (v j) f ^ 2) (energy f)
  core : ∀ j, ∃ f : ℕ → Euc d → ℝ, (∀ n, f n ∈ testFunctions S) ∧
    Tendsto (fun n => mass (f n - v j)) atTop (𝓝 0) ∧
    Tendsto (fun n => energy (f n)) atTop (𝓝 (dirichletEig0 S j))

/-- Diagonal heat expansion and free heat kernel domination. -/
def HeatAt (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (s : ℝ) (x : Euc d) : Prop :=
  ∃ a : ℝ,
    HasSum (fun j => Real.exp (-s * dirichletEig0 S j) * v j x ^ 2) a ∧
    a ≤ (4 * Real.pi * s) ^ (-((d : ℝ) / 2))

def SpectralData : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {S : Set (Euc d)}, IsFiniteVolOpen S →
    ∃ v : ℕ → Euc d → ℝ, Modes S v

variable {v : ℕ → Euc d → ℝ} {f g w : Euc d → ℝ}

theorem Modes.normal (h : Modes S v) (j : ℕ) : mass (v j) = 1 := by
  simpa only [mass, sq, l2Inner, ite_true] using h.orth j j

theorem sqInt (hf : MemLp f 2) : Integrable (fun x => f x ^ 2) := by
  simp only [sq]
  exact hf.integrable_mul hf

theorem memTest (hf : f ∈ testFunctions S) : MemLp f 2 :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

theorem inner_eq (hf : MemLp f 2) (hg : MemLp g 2) :
    inner ℝ (hf.toLp f) (hg.toLp g) = l2Inner f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply, mul_comm]

theorem norm_sq_eq (hf : MemLp f 2) : ‖hf.toLp f‖ ^ 2 = mass f := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, mass, l2Inner]
  simp only [sq]

theorem Modes.bessel (h : Modes S v) (hf : MemLp f 2) (I : Finset ℕ) :
    ∑ j ∈ I, l2Inner (v j) f ^ 2 ≤ mass f := by
  have ho : Orthonormal ℝ (fun j => (h.lp j).toLp (v j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq, h.orth]
  simpa only [inner_eq, Real.norm_eq_abs, sq_abs, norm_sq_eq] using
    ho.sum_inner_products_le (x := hf.toLp f) (s := I)

theorem multLp (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1) (hf : MemLp f 2) :
    MemLp (w * f) 2 := by
  refine hf.of_le (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (w x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

theorem multMass (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1) (hf : MemLp f 2) :
    mass (w * f) ≤ mass f := by
  refine integral_mono (sqInt (multLp hw hb hf)) (sqInt hf) fun x => ?_
  rw [Pi.mul_apply, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

/-- A single multiplier applied to the entire family gives a contraction. -/
theorem Modes.contract (h : Modes S v) (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1)
    (hf : MemLp f 2) (hf' : mass f = 1) (I : Finset ℕ) :
    ∑ j ∈ I, l2Inner f (w * v j) ^ 2 ≤ 1 := by
  refine le_trans ?_ ((h.bessel (multLp hw hb hf) I).trans ((multMass hw hb hf).trans_eq hf'))
  apply Finset.sum_le_sum
  intro j _
  apply le_of_eq
  have he : l2Inner f (w * v j) = l2Inner (v j) (w * f) := by
    unfold l2Inner
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring
  rw [he]

private theorem neEmpty (hS : IsFiniteVolOpen S) : S ≠ ∅ := by
  intro he
  have h := hS.2.1
  simp [he] at h

abbrev indices (S : Set (Euc d)) (t : ℝ) := Finset.range (strictCount S t)

theorem mem_indices (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (j : ℕ) :
    j ∈ indices S t ↔ dirichletEig0 S j < t := by
  have hmono := dirichletEig0_mono hd hS.1 (Set.ne_empty_iff_nonempty.mp (neEmpty hS))
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp
    (dirichletEig0_tendsto_atTop hd hS) t).exists_forall_of_atTop
  have hf : {i : ℕ | dirichletEig0 S i < t}.Finite :=
    (Set.finite_lt_nat M).subset fun i hi => lt_of_not_ge fun h => not_lt.mpr (hM i h) hi
  unfold indices strictCount
  rw [Finset.mem_range, ite_eq_right (neEmpty hS)]
  constructor
  · intro hj
    by_contra! he
    have hs : {i : ℕ | dirichletEig0 S i < t} ⊆ (Finset.range j : Set ℕ) :=
      fun i hi => Finset.mem_range.mpr (lt_of_not_ge fun h => not_lt.mpr (he.trans (hmono h)) hi)
    have hc := Set.ncard_le_ncard hs (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at hc
    exact not_lt.mpr hc hj
  · intro hj
    have hs : (Finset.range (j + 1) : Set ℕ) ⊆ {i : ℕ | dirichletEig0 S i < t} :=
      fun i hi => (hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans_lt hj
    have hc := Set.ncard_le_ncard hs hf
    rw [Set.ncard_coe_finset, Finset.card_range] at hc
    exact hc

theorem riesz_one (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (t : ℝ) :
    riesz S 1 t = ∑ j ∈ indices S t, (t - dirichletEig0 S j) := by
  simp only [riesz, one_ne_zero, ↓reduceIte, rieszMean, neEmpty hS, Real.rpow_one]
  rw [tsum_eq_sum (s := indices S t)]
  · exact Finset.sum_congr rfl fun j hj =>
      max_eq_left (sub_nonneg.mpr ((mem_indices hd hS j).mp hj).le)
  · intro j hj
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp (mt (mem_indices hd hS j).mpr hj)))

def constant (d : ℕ) : ℝ := Real.exp 1 * (4 * Real.pi) ^ (-((d : ℝ) / 2))

theorem constant_pos (d : ℕ) : 0 < constant d := by unfold constant; positivity

theorem density (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (ht : 0 < t) (ht' : t ≤ 1)
    (x : Euc d) (h : HeatAt S v t⁻¹ x) :
    ∑ j ∈ indices S t, v j x ^ 2 ≤ constant d * t := by
  obtain ⟨a, ha, hb⟩ := h
  calc
    _ ≤ Real.exp 1 * (∑ j ∈ indices S t, Real.exp (-t⁻¹ * dirichletEig0 S j) * v j x ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (sq_nonneg _)
      rw [Real.one_le_exp_iff, neg_mul, ← sub_eq_add_neg, sub_nonneg, ← div_eq_inv_mul,
        div_le_iff₀ ht, one_mul]
      exact ((mem_indices (by omega) hS j).mp hj).le
    _ ≤ Real.exp 1 * a := mul_le_mul_of_nonneg_left
      ((ha.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ha.tsum_eq)
      (Real.exp_pos _).le
    _ ≤ Real.exp 1 * (4 * Real.pi * t⁻¹) ^ (-((d : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = constant d * t ^ ((d : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ht.le,
        Real.rpow_neg ht.le, inv_inv, constant, mul_assoc]
    _ ≤ constant d * t := by
      apply mul_le_mul_of_nonneg_left _ (constant_pos d).le
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht'
        (show (1:ℝ) ≤ (d : ℝ) / 2 by exact le_div_iff₀ (by norm_num) |>.mpr (by
          rw [one_mul]; exact_mod_cast hd))

/-- A finite positive spectral part, also defined for an empty domain. -/
def positive (U : Set (Euc d)) (t : ℝ) (y : ℕ → Euc d → ℝ) (f : Euc d → ℝ) :=
  ∑ i ∈ indices U t, (t - dirichletEig0 U i) * l2Inner (y i) f ^ 2

structure Trace (U : Set (Euc d)) (t : ℝ) (y : ℕ → Euc d → ℝ) : Prop where
  norm : ∀ i ∈ indices U t, MemLp (y i) 2 ∧ mass (y i) = 1
  bound : ∀ f ∈ testFunctions U, t * mass f - energy f ≤ positive U t y f
  nonneg : ∀ i ∈ indices U t, 0 ≤ t - dirichletEig0 U i
  total : (∑ i ∈ indices U t, (t - dirichletEig0 U i)) = riesz U 1 t

theorem trace_exists (data : SpectralData) (hd : 2 ≤ d) (hU : IsOpen U)
    (hvol : volume U < ⊤) (t : ℝ) : ∃ y, Trace U t y := by
  rcases U.eq_empty_or_nonempty with he | hn
  · subst U
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · simp [indices, strictCount]
    · intro f hf
      have hz : f = 0 := by
        funext x
        by_contra hx
        exact hf.2.2 (subset_tsupport _ (Function.mem_support.mpr hx))
      rw [hz]
      simp [mass, energy, gradSq, pd, positive, indices, strictCount]
    · simp [indices, strictCount]
    · simp [indices, strictCount, riesz, rieszMean]
  have hv : IsFiniteVolOpen U := ⟨hU, hU.measure_pos volume hn, hvol⟩
  obtain ⟨y, hy⟩ := data hd hv
  have hd' : 1 ≤ d := by omega
  have hpos : ∀ i ∈ indices U t, 0 ≤ t - dirichletEig0 U i :=
    fun i hi => sub_nonneg.mpr ((mem_indices hd' hv i).mp hi).le
  refine ⟨y, fun i _ => ⟨hy.lp i, hy.normal i⟩, ?_, hpos, (riesz_one hd' hv t).symm⟩
  intro f hf
  obtain ⟨hm, he⟩ := hy.parseval f hf
  let a := fun i => max (t - dirichletEig0 U i) 0 * l2Inner (y i) f ^ 2
  have ha : HasSum a (∑ i ∈ indices U t, a i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have h := not_lt.mp (mt (mem_indices hd' hv i).mpr hi)
    simp only [a, max_eq_right (sub_nonpos.mpr h), zero_mul]
  have eq : positive U t y f = ∑ i ∈ indices U t, a i :=
    Finset.sum_congr rfl fun i hi => by simp only [a, max_eq_left (hpos i hi)]
  rw [eq]
  refine hasSum_le ?_ ((hm.mul_left t).sub he) ha
  intro i
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

variable {y : ℕ → Euc d → ℝ}

theorem Trace.sum (h : Trace U t y) (hv : Modes S v)
    (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1) (I : Finset ℕ) :
    ∑ j ∈ I, positive U t y (w * v j) ≤ riesz U 1 t := by
  unfold positive
  rw [Finset.sum_comm, ← h.total]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (h.nonneg i hi)
    (hv.contract hw hb (h.norm i hi).1 (h.norm i hi).2 I)

theorem Modes.tangent (h : Modes S v) (j : ℕ) (hf : f ∈ testFunctions S) :
    dirichletEig0 S j * (2 * l2Inner (v j) f - 1) ≤ energy f := by
  have he := (h.parseval f hf).2
  have hle := he.summable.sum_le_tsum {j}
    (fun i _ => mul_nonneg (dirichletEig0_nonneg S i) (sq_nonneg _))
  rw [Finset.sum_singleton, he.tsum_eq] at hle
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (l2Inner (v j) f - 1)])
    (dirichletEig0_nonneg S j)) hle

end ObstacleTrial
end Drum
end
