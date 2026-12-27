-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ} {U : Set (Euc d)} {k σ r : ℝ}

theorem loss_pos (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) {s : ℝ} (hs : 0 < s) :
    0 < loss U s :=
  loss_pos_of_poincare hU (core_poincare hd hU) hs

/-- Fourier density of the squared error of a test with transform u.
Frequency ξ is in cycles per unit length. -/
def fourierResidual (U : Set (Euc d)) (u : Euc d → ℂ) (ξ : Euc d) : ℝ :=
  ‖(∫ x in U, Complex.exp ((-2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I)) - u ξ‖ ^ 2

def radialCost (U : Set (Euc d)) (u : Euc d → ℂ) (w : ℝ → ℝ) (ξ : Euc d) : ℝ :=
  fourierResidual U u ξ + w (2 * Real.pi * ‖ξ‖) * ‖u ξ‖ ^ 2

def chordCost (d : ℕ) (σ k p : ℝ) : ℝ :=
  (multiplier ((d : ℝ) + 2 * σ - 2) (p / k))⁻¹ - 1

/-- Open argument in §§2–3. The averaged modulated projection and its
Cauchy–Schwarz estimate, with approximation in the Dirichlet form norm. -/
def ProjectionEstimate : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 1 ≤ σ →
    ∃ (u : Euc d → ℂ) (v : ℕ → Euc d → ℝ),
     (∀ n, v n ∈ testFunctions U) ∧
     Integrable (radialCost U u (chordCost d σ k)) ∧
     (∫ ξ, radialCost U u (chordCost d σ k) ξ) ≤ freq U σ k ∧
     ∀ s : ℝ, 0 < s →
      Integrable (radialCost U u (fun p => s * p ^ 2)) ∧
      Tendsto (fun n => cost U s (v n)) atTop
        (𝓝 (∫ ξ, radialCost U u (fun p => s * p ^ 2) ξ))

theorem multiplier_lower (hm : SharpMultiplier) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hk : 0 < k) (hs : 1 ≤ σ) (hp : ProjectionEstimate) :
    loss U (timeScale d σ k) ≤ freq U σ k := by
  obtain ⟨u, v, hv, hi, hproj, hlim⟩ := hp hd hU hk hs
  have ht := timeScale_pos hd (show 0 ≤ σ by linarith) hk
  obtain ⟨hi', hlim'⟩ := hlim _ ht
  have ha : 1 ≤ (d : ℝ) + 2 * σ - 2 := by
    have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (ge_of_tendsto hlim' (Eventually.of_forall fun n => loss_le_cost ht.le (hv n))).trans
    (le_trans (integral_mono hi' hi ?_) hproj)
  intro ξ
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  let p := 2 * Real.pi * ‖ξ‖
  calc
    timeScale d σ k * p ^ 2 = (((d : ℝ) + 2 * σ - 2) + 2) / 12 * (p / k) ^ 2 := by
      unfold timeScale
      field_simp
      ring
    _ ≤ _ := (hm _ ha).1 _ (div_nonneg (by unfold p; positivity) hk.le)

/-- Squared amplitude after clipping at height 1. -/
def clipSq (z v : ℝ) : ℝ := min 1 ((1 + z) * v ^ 2)

theorem clipped_error {z : ℝ} (hz : 0 < z) (v : ℝ) :
    1 - clipSq z v ≤ (1 + z⁻¹) * (1 - v) ^ 2 := by
  unfold clipSq
  rcases le_total 1 ((1 + z) * v ^ 2) with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h]
    field_simp
    nlinarith [sq_nonneg (1 - (1 + z) * v)]

/-- Open step in §3. Integrated trial estimate for the clipped plane waves.
The last term uses the upper bound on the gradient from the chain rule. -/
def ClippedRayleigh : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 1 ≤ σ → ∀ v ∈ testFunctions U, ∀ z : ℝ, 0 < z →
      (∫ x in U, clipSq z (v x)) - 6 * timeScale d σ k * (1 + z) * energy v ≤
      riesz U σ (k ^ 2) / (weylConst σ d * k ^ ((d : ℝ) + 2 * σ))

theorem clip_integral (hU : IsFiniteVolOpen U) {v : Euc d → ℝ}
    (hv : v ∈ testFunctions U) {z : ℝ} (hz : 0 < z) :
    vol U - (∫ x in U, clipSq z (v x)) ≤ (1 + z⁻¹) * ∫ x in U, (1 - v x) ^ 2 := by
  have hc : IntegrableOn (fun _ : Euc d => (1 : ℝ)) U := integrableOn_const hU.2.2.ne
  have hw : IntegrableOn (fun x => clipSq z (v x)) U := by
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.min (continuous_const.mul (hv.1.continuous.pow 2))
    · exact hv.2.1.comp_left (g := clipSq z) (by simp [clipSq])
  have hv2 : Integrable (fun x => v x ^ 2) :=
    (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hv.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
  have hv1 : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have hi : IntegrableOn (fun x => (1 - v x) ^ 2) U := by
    simp_rw [sub_sq, one_pow, mul_one]
    exact (hc.sub (hv1.integrableOn.const_mul _)).add hv2.integrableOn
  have hu : vol U = ∫ _ in U, (1 : ℝ) := by simp [vol, Measure.real]
  rw [hu, ← integral_sub hc hw, ← integral_const_mul]
  exact integral_mono (hc.sub hw) (hi.const_mul _) fun x => clipped_error hz (v x)

theorem clipped_upper (hc : ClippedRayleigh) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    (hk : 0 < k) (hs : 1 ≤ σ) (hr : 0 < r) :
    freq U σ k ≤ (1 + 6 * timeScale d σ k / r) * loss U r := by
  let t := timeScale d σ k
  have ht : 0 < t := timeScale_pos hd (show 0 ≤ σ by linarith) hk
  let z := r / (6 * t)
  have hz : 0 < z := by unfold z; positivity
  have hi : z⁻¹ = 6 * t / r := inv_div _ _
  have he : 6 * t * (1 + z) = (1 + z⁻¹) * r := by rw [hi]; unfold z; field_simp; ring
  change _ ≤ (1 + 6 * t / r) * _
  rw [← hi, mul_comm, ← div_le_iff₀ (by positivity : 0 < 1 + z⁻¹)]
  refine le_loss fun v hv => (div_le_iff₀ (by positivity : 0 < 1 + z⁻¹)).mpr ?_
  have htrial := hc hd hU hk hs v hv z hz
  have hclip := clip_integral hU hv hz
  rw [mul_comm, cost, mul_add, ← mul_assoc (1 + z⁻¹), ← he]
  unfold freq
  unfold t
  linarith

theorem heatComparison_proof (hm : SharpMultiplier) (hp : ProjectionEstimate)
    (hc : ClippedRayleigh) : HeatComparison := by
  intro d hd U hU k σ hk hσ
  have ht := timeScale_pos hd (show 0 ≤ σ by linarith) hk
  have hup {r : ℝ} (hr : 0 < r) := clipped_upper hc hd hU hk hσ hr
  refine ⟨multiplier_lower hm hd hU hk hσ hp, fun _ hr => hup hr, ?_⟩
  have h := hup ht
  rwa [mul_div_cancel_right₀ _ ht.ne', show (1:ℝ) + 6 = 7 by norm_num] at h

end Drum
end
