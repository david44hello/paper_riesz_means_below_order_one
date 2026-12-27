-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseTrace

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ}

/-- All row bounds and the two diagonal sums of a real finite Fourier family. -/
structure Frame (n m : ℕ) where
  f : Vec m
  pos : ∀ i, 0 < f i
  row : Euc n → Vec m
  slope : Euc n → Euc n → Vec m
  plus : ℝ
  minus : ℝ
  sum_f : ∀ y, sumPlus f (row y) = plus
  sum_inv : ∀ y, sumMinus f (row y) = minus
  rows : ∀ y g, RowBounds n f (row y) (slope y g) ‖g‖

abbrev Plane (n : ℕ) := ℝ → Euc n → Euc (n + 1)

def sliced (p : Plane n) (w : Euc (n+1) → ℝ) (t : ℝ) := ∫ y, w (p t y)

def kinetic (v : Euc d → ℝ) (x : Euc d) := c ^ 2 * gradSq v x

/-- The precise Fubini identities for the compactly supported quantities. -/
structure Slices (p : Plane n) (b : ℝ) (U : Set (Euc (n+1))) (w : Euc (n+1) → ℝ) : Prop where
  integrable : ∀ t, Integrable (fun y => w (p t y))
  it : IntervalIntegrable (sliced p w) volume 0 b
  integral : (∫ t in (0 : ℝ)..b, sliced p w t) = ∫ x in U, w x

/-- A concrete finite compression with diagonal F. The last equation is
the transverse integration by parts identity before applying any estimates.
The row products and the entrywise identities are exact. -/
structure Realization (F : Frame n m) (A : CountSlice (n+1) m)
    (p : Plane n) (g : ℝ → Euc n → Euc n) (U : Set (Euc (n+1)))
    (v : Euc (n+1) → ℝ) (i : Fin (n+1)) : Prop where
  axis : A.axis = i
  good : A.Good v
  sW : Slices p A.b U (W v)
  sQ : Slices p A.b U (kinetic v)
  sV : Slices p A.b U (variation i v)
  grad : ∀ t y, ‖g t y‖ = variation i v (p t y)
  diag : A.R = Matrix.diagonal (fun j => √(F.f j))
  zero : ∀ t, A.E t = 0
  K : ∀ t i j, A.K t i j = (F.f i - F.f j) ^ 2 * A.T t i j / 2
  intT : ∀ t j, Integrable (fun y => W v (p t y) * F.row y j ^ 2)
  intQ : ∀ t j, Integrable (fun y => kinetic v (p t y) * F.row y j ^ 2)
  T : ∀ t j, A.T t j j = ∫ y, W v (p t y) * F.row y j ^ 2
  Q : ∀ t j, A.Q t j j = ∫ y, kinetic v (p t y) * F.row y j ^ 2
  iw : ∀ t j k, Integrable (fun y => wedge (F.row y) (F.slope y (g t y)) j k)
  ibp : ∀ t j k, (F.f j ^ 2 - F.f k ^ 2) * A.T t j k =
    ∫ y, wedge (F.row y) (F.slope y (g t y)) j k

namespace Realization

variable {F : Frame n m} {A : CountSlice (n+1) m}
    {p : Plane n} {g : ℝ → Euc n → Euc n} {U : Set (Euc (n+1))}
    {v : Euc (n+1) → ℝ} {i : Fin (n+1)}
    (h : Realization F A p g U v i)

include h

theorem inv_diag : A.R⁻¹ = Matrix.diagonal (fun j => (√(F.f j))⁻¹) := by
  let M := Matrix.diagonal (fun j => (√(F.f j))⁻¹)
  have he : A.R * M = 1 := by
    rw [h.diag, Matrix.diagonal_mul_diagonal]
    have he : (fun j => √(F.f j) * (√(F.f j))⁻¹) = (fun _ : Fin m => (1 : ℝ)) := by
      ext j; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (F.pos j)).ne'
    rw [he, Matrix.diagonal_one]
  change A.R⁻¹ = M
  exact left_inv_eq_right_inv h.good.inv he

theorem H_entry (t : ℝ) (j k : Fin m) :
    A.H t j k = (F.f j - F.f k) ^ 2 * A.T t j k / (2 * √(F.f j) * √(F.f k)) := by
  rw [CountSlice.H, h.zero, add_zero, h.inv_diag, Matrix.mul_diagonal, Matrix.diagonal_mul, h.K]
  ring

theorem comm_bound (t : ℝ) :
    negativeTrace (A.H t) ≤ coeff n * sliced p (variation i v) t := by
  apply integrated_commutator F.pos F.row (fun y => F.slope y (g t y))
    (fun y => variation i v (p t y)) (fun _ => Real.sqrt_nonneg _) (h.sV.integrable t)
    _ (h.iw t) (A.T t) _ (h.ibp t) (h.H_entry t)
  intro y
  rw [← h.grad]
  exact F.rows _ _

theorem comm_total :
    (∫ t in (0 : ℝ)..A.b, negativeTrace (A.H t)) ≤ coeff n * ∫ x in U, variation i v x := by
  rw [← h.sV.integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on h.good.hb.le h.good.ik (h.sV.it.const_mul _)
    (fun t _ => h.comm_bound t)

theorem signal_at (t : ℝ) :
    A.signal t = F.plus * sliced p (W v) t - F.minus * sliced p (kinetic v) t := by
  have he := trace_signal F.row (fun y => W v (p t y)) (fun y => kinetic v (p t y))
    (P := A.T t) (R := A.Q t) (h.intT t) (h.intQ t) (h.T t) (h.Q t) F.sum_f F.sum_inv
  refine Eq.trans ?_ he
  unfold CountSlice.signal
  rw [h.inv_diag, h.diag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, ← pow_two, Real.sq_sqrt (F.pos j).le]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, ← pow_two, inv_pow, Real.sq_sqrt (F.pos j).le]
    ring

theorem signal_total :
    (∫ t in (0 : ℝ)..A.b, A.signal t) =
      F.plus * (∫ x in U, W v x) - F.minus * (∫ x in U, kinetic v x) := by
  simp_rw [h.signal_at]
  rw [intervalIntegral.integral_sub (h.sW.it.const_mul _) (h.sQ.it.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    h.sW.integral, h.sQ.integral]

end Realization


/-- Existence of finite real Fourier families with exact matrix entries,
one-sided cubature and the compactly supported trial. No trace estimate is
postulated here. -/
def FiniteInput : Prop :=
  ∀ {n : ℕ} {U : Set (Euc (n+1))}, IsFiniteVolOpen U →
    ∀ v ∈ testFunctions U, ∀ i : Fin (n+1), ∀ δ : ℝ, 0 < δ →
      ∃ (m : ℕ) (F : Frame n m) (A : CountSlice (n+1) m) (p : Plane n)
        (g : ℝ → Euc n → Euc n),
        Realization F A p g U v i ∧
        weylConst (1/2) n - δ ≤ F.plus ∧ F.minus ≤ weylConst (-1/2) n

theorem bulk_sum {U : Set (Euc (n+1))} {v : Euc (n+1) → ℝ} (hv : v ∈ testFunctions U) :
    π * weylConst 0 (n+1) * (∫ x in U, countBulk v x) =
      weylConst (1/2) n * (∫ x in U, W v x) -
      weylConst (-1/2) n * (∫ x in U, kinetic v x) := by
  have hw := W_test hv
  have hi : IntegrableOn (W v) U :=
    (hw.1.continuous.integrable_of_hasCompactSupport hw.2.1).integrableOn
  have hg := grad_int hv
  change π * weylConst 0 (n+1) * (∫ x in U, W v x - (↑(n+1 : ℕ) : ℝ) * c ^ 2 * gradSq v x) = _
  unfold kinetic
  rw [integral_sub hi (hg.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul, neg_half_weyl, half_weyl, Nat.cast_succ]
  ring

theorem fourier_of_finite (H : FiniteInput) : TransverseFourierInput := by
  intro d hd U hU v hv i ε hε
  cases d with
  | zero => omega
  | succ n =>
    have hW : 0 ≤ ∫ x in U, W v x := integral_nonneg fun _ => sq_nonneg _
    have hQ : 0 ≤ ∫ x in U, kinetic v x := integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (grad_nonneg v x)
    let δ := ε / (1 + ∫ x in U, W v x)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨m,F,A,p,g,hR,ha,hb⟩ := H hU v hv i δ hδ
    refine ⟨m, A, hR.axis, hR.good, ?_, ?_⟩
    · rw [bulk_sum hv, hR.signal_total]
      have he : δ * (1 + ∫ x in U, W v x) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [he, hδ, mul_le_mul_of_nonneg_right ha hW, mul_le_mul_of_nonneg_right hb hQ]
    · refine hR.comm_total.trans ?_
      rw [coeff, mul_assoc]
      exact le_add_of_nonneg_right hε.le

end Transverse
end Drum
end
