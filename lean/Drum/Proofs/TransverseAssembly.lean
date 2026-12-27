-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseGram

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {P : Window n} {v : Euc (n+1) → ℝ} {U : Set (Euc (n+1))}
    {F : Frame n m}

def field (P : Window n) (v : Euc (n+1) → ℝ) (t : ℝ) (y : Euc n) :=
  transverse P.i (W v) (P.point t y)

def cutDerivative (F : Frame n m) (P : Window n) (v : Euc (n+1) → ℝ)
    (t : ℝ) (y : Euc n) := F.slope y (field P v t y)

theorem cutDerivative_eq (P : Window n) (h : Modes F) (hv : v ∈ testFunctions U)
    (t : ℝ) (y : Euc n) (j : Fin m) :
    cutDerivative F P v t y j =
      applyGrad (fun z => W v (P.point t z)) (fun z => F.row z j) y := by
  rw [cutDerivative, h.gradient]
  unfold applyGrad
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Window.point plane
  rw [pd_slice ((W_test hv).1.differentiable (by simp))]
  rfl

theorem wedge_entry (P : Window n) (h : Modes F) (hv : v ∈ testFunctions U)
    (t : ℝ) (j k : Fin m) :
    Integrable (fun y => wedge (F.row y) (cutDerivative F P v t y) j k) ∧
    (F.f j ^ 2 - F.f k ^ 2) * (slice P F v).T t j k =
      ∫ y, wedge (F.row y) (cutDerivative F P v t y) j k := by
  have hw := W_test hv
  have he : Smooth (fun y => W v (P.point t y)) := hw.1.comp (insert_smooth P.i (P.a + t))
  simp only [wedge, cutDerivative_eq P h hv]
  exact transverse_parts he (compact_slice _ _ hw.2.1) (h.smooth j) (h.smooth k)
    (h.laplace j) (h.laplace k)

def TrialBound (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ) :=
  ∀ u, ContDiff ℝ 1 u →
    energy ((slice P F v).trial v u) - mass ((slice P F v).trial v u) ≤
      freeForm P.b (slice P F v).L u +
      ∫ x in {x : Euc (n+1) | x P.i ∈ Icc P.a (P.a + P.b)},
        CountSlice.axialGap (π / 2 * v x) (trialMap P F (deriv u) x)
          (π / 2 * pd P.i v x * trialMap P F u x)

theorem slice_good (hp : P.Covers v) (hv : v ∈ testFunctions U)
    (h : Modes F) (hF : Contract F P.χ) (ht : TrialBound P F v) : (slice P F v).Good v := by
  have hw := W_local hv
  have hk := kinetic_local hv
  have hR : (slice P F v).R.PosDef :=
    Matrix.PosDef.diagonal (fun j => Real.sqrt_pos.mpr (F.pos j))
  obtain ⟨hl,hs,hn,hb⟩ := SL_cont (slice P F v)
    (gram_cont P h (hw.compact hv.2.1) hw.cont)
    (gram_cont P h (hk.compact hv.2.1) hk.cont) (K_cont P h hv) continuous_const
  refine ⟨P.hb, hR, ?_, hl.continuousOn, fun t _ => L_symm P F v t, ?_,
    hb.intervalIntegrable _ _, hs.intervalIntegrable _ _, hn.intervalIntegrable _ _,
    fun _ hu => trialMap_smooth P h hu, ht⟩
  · let r := fun j => √(F.f j)
    have hr : ∀ j, 0 < r j := fun j => Real.sqrt_pos.mpr (F.pos j)
    change (Matrix.diagonal r)⁻¹ * Matrix.diagonal r = 1
    rw [diag_inv r hr, Matrix.diagonal_mul_diagonal]
    have he : (fun j => (r j)⁻¹ * r j) = fun _ : Fin m => (1 : ℝ) := by
      ext j; exact inv_mul_cancel₀ (hr j).ne'
    rw [he, Matrix.diagonal_one]
  · exact fun t _ O _ i => diag_test (slice P F v) (fun j => √(F.f j))
      (fun j => Real.sqrt_pos.mpr (F.pos j)) rfl t (gram_W_le hp hv h hF t)
      (gram_Q_nonneg hv h t) O i

theorem realize (hp : P.Covers v) (hU : IsFiniteVolOpen U) (hv : v ∈ testFunctions U)
    (h : Modes F) (hF : Contract F P.χ) (ht : TrialBound P F v) :
    Realization F (slice P F v) P.point (field P v) U v P.i := by
  have hw := W_local hv
  have hk := kinetic_local hv
  refine ⟨rfl, slice_good hp hv h hF ht, hw.slices hp hU hv, hk.slices hp hU hv,
    (variation_local hv P.i).slices hp hU hv, fun t y => transverse_norm _ _ _,
    rfl, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_,
    fun t j k => (wedge_entry P h hv t j k).1, fun t j k => (wedge_entry P h hv t j k).2⟩
  · exact fun t j => slice_integrable P t (hw.compact hv.2.1) hw.cont
      (show Continuous (fun y => F.row y j ^ 2) from (h.smooth j).continuous.pow 2)
  · exact fun t j => slice_integrable P t (hk.compact hv.2.1) hk.cont
      (show Continuous (fun y => F.row y j ^ 2) from (h.smooth j).continuous.pow 2)
  · intro t j; simp only [slice, gram, Matrix.of_apply, pow_two]
  · intro t j; simp only [slice, gram, Matrix.of_apply, pow_two]

/-- A spectral-only approximation input independent of the domain, axis,
test function and coefficient paths. -/
def ModeInput : Prop :=
  ∀ (n : ℕ) (χ : Euc n → ℝ), Smooth χ → HasCompactSupport χ →
    (∀ y, χ y ∈ Icc (0 : ℝ) 1) → ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (F : Frame n m), Modes F ∧ Contract F χ ∧
      weylConst (1/2) n - δ ≤ F.plus ∧ F.minus ≤ weylConst (-1/2) n

theorem finite_of_modes (hm : ModeInput)
    (htrial : ∀ {n m : ℕ} {P : Window n} {U : Set (Euc (n+1))} {v : Euc (n+1) → ℝ}
      {F : Frame n m}, P.Covers v → v ∈ testFunctions U → Modes F → Contract F P.χ →
        TrialBound P F v) : FiniteInput := by
  intro n U hU v hv i δ hδ
  obtain ⟨P, rfl, hp⟩ := exists_window hv.2.1 i
  obtain ⟨m,F,h,hF,ha,hb⟩ := hm n _ P.smooth P.compact P.bound δ hδ
  exact ⟨m,F,_,_,_,realize hp hU hv h hF (htrial hp hv h hF),ha,hb⟩

end Transverse
end Drum
end
