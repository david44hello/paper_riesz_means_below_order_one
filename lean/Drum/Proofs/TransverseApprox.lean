-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseQuadrature

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n N : ℕ} {B K : Set (Euc n)} {A : Euc n → ℝ} {e r : ℝ}

instance angular_finite_compacts (n : ℕ) : IsFiniteMeasureOnCompacts (angular n) :=
  ⟨fun {_} h => angular_finite h⟩

/-- Uniform quadrature error for a fixed continuous function. -/
theorem approx_cont (hB : IsCompact B) (hA : ContinuousOn A B) (he : 0 < e) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {N : ℕ} (S : Sample n N), AccurateOn (angular n) B η S →
      |S.sum A - ∫ p in B, A p ∂angular n| ≤ e := by
  let V := (angular n).real B
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp (hB.uniformContinuousOn_of_continuous hA)
    (e / (1 + V)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hd] with η hη
  intro N S hS
  have h := hS A (e / (1 + V)) (hA.integrableOn_compact hB) (by positivity) (by
    intro x hx y hy hxy
    simpa only [Real.dist_eq] using (hh x hx y hy (hxy.trans hη.2)).le)
  refine h.trans ?_
  change e / (1 + V) * V ≤ _
  field_simp
  linarith

def directional (A : Euc n → ℝ) (g p : Euc n) : ℝ := A p * coordPhase p g ^ 2

theorem directional_cont (hA : ContinuousOn A B) (g : Euc n) :
    ContinuousOn (directional A g) B :=
  hA.mul ((continuous_id.inner continuous_const).pow 2).continuousOn


private theorem dir_bound {p q : Euc n} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (g : Euc n) (A : Euc n → ℝ) :
    |directional A g p - directional A g q| ≤
      (|A p - A q| + |A q| * (2 * dist p q)) * ‖g‖ ^ 2 := by
  have h1 : |coordPhase p g| ≤ ‖g‖ :=
    (abs_real_inner_le_norm p g).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  have h2 : |coordPhase q g| ≤ ‖g‖ :=
    (abs_real_inner_le_norm q g).trans (mul_le_of_le_one_left (norm_nonneg _) hq)
  have h3 : |coordPhase p g - coordPhase q g| ≤ dist p q * ‖g‖ := by
    rw [coordPhase, coordPhase, ← inner_sub_left, dist_eq_norm]
    exact abs_real_inner_le_norm _ _
  have h4 : |coordPhase p g + coordPhase q g| ≤ 2 * ‖g‖ := (abs_add_le _ _).trans (by linarith)
  have h5 : |coordPhase p g ^ 2 - coordPhase q g ^ 2| ≤ 2 * dist p q * ‖g‖ ^ 2 := by
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul h4 h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h6 : |coordPhase p g ^ 2| ≤ ‖g‖ ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [show directional A g p - directional A g q =
      (A p - A q) * coordPhase p g ^ 2 + A q * (coordPhase p g ^ 2 - coordPhase q g ^ 2)
        by unfold directional; ring, add_mul (|A p - A q|), mul_assoc (|A q|)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))

private theorem uniform_dir (hB : IsCompact B) (hin : B ⊆ Metric.ball 0 1)
    (hA : ContinuousOn A B) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y < r → ∀ g,
      |directional A g x - directional A g y| ≤ e * ‖g‖ ^ 2 := by
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn hA
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hA) (e/2) (by positivity)
  have hn : ∀ x ∈ B, ‖x‖ ≤ 1 := fun x hx => le_of_lt (by simpa using hin hx)
  refine ⟨min δ (e / (4 * (|M| + 1))), by positivity, ?_⟩
  intro x hx y hy hxy g
  obtain ⟨hxy1,hxy2⟩ := lt_min_iff.mp hxy
  have ha := hh _ hx _ hy hxy1
  rw [Real.dist_eq] at ha
  have hb := (lt_div_iff₀ (by positivity : 0 < 4 * (|M| + 1))).mp hxy2
  have hv : |A y| ≤ |M| := (show |A y| ≤ M by simpa using hM y hy).trans (le_abs_self _)
  refine (dir_bound (hn _ hx) (hn _ hy) g A).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [ha,hb,(show 0 ≤ dist x y from dist_nonneg), mul_le_mul_of_nonneg_right hv ((show 0 ≤ dist x y from dist_nonneg))]

theorem approx_directions (hB : IsCompact B) (hin : B ⊆ Metric.ball 0 1)
    (hA : ContinuousOn A B) (he : 0 < e) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {N : ℕ} (S : Sample n N), AccurateOn (angular n) B η S →
      ∀ g, |S.sum (directional A g) - ∫ p in B, directional A g p ∂angular n| ≤ e * ‖g‖ ^ 2 := by
  let V := (angular n).real B
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨δ,hd,hh⟩ := uniform_dir hB hin hA (show 0 < e / (1 + V) by positivity)
  filter_upwards [Ioo_mem_nhdsGT hd] with η hη
  intro N S hS g
  have h := hS (directional A g) (e / (1 + V) * ‖g‖ ^ 2)
    ((directional_cont hA g).integrableOn_compact hB)
    (by positivity) (fun x hx y hy hxy => hh x hx y hy (hxy.trans hη.2) g)
  have he' : e / (1 + V) * V ≤ e := by field_simp; linarith
  refine h.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he' (sq_nonneg _)

/-- Uniform approximation simultaneously for every compactly supported
test in the sampling inequality. -/
theorem approx_spectrum (_hB : IsCompact B) (hK : IsCompact K) (he : 0 < e) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {N : ℕ} (S : Sample n N), AccurateOn (angular n) B η S →
      ∀ G : Euc n → ℝ, Continuous G → HasCompactSupport G → tsupport G ⊆ K →
        S.sum (spectrum G) ≤ (1 + e) * (∫ x, G x ^ 2) := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  let L := 4 * |R| * volume.real K
  let V := (angular n).real B
  have hl : 0 ≤ L := by unfold L; positivity
  have hV : 0 ≤ V := measureReal_nonneg
  have hKR : ∀ x ∈ K, ‖x‖ ≤ |R| := fun x hx => by
    simpa [Metric.mem_closedBall] using (Metric.mem_closedBall.mp (hR hx)).trans (le_abs_self R)
  have hd : 0 < e / (1 + L * V) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hd, self_mem_nhdsWithin] with η hη hp
  intro N S hS G hG hC hs
  let E := ∫ x, G x ^ 2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hp' : 0 < η := hp
  have hh := hS (spectrum G) (L * η * E) (spectrum_int hG hC).integrableOn
    (by positivity) (by
      intro x hx y hy hxy
      exact (spectrum_osc hK (abs_nonneg R) hKR hG hC hs x y).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy.le hl) hE))
  have ht : (∫ p in B, spectrum G p ∂angular n) ≤ E :=
    (setIntegral_le_integral (spectrum_int hG hC) (Eventually.of_forall (spectrum_nonneg G))).trans_eq
      (spectrum_total hG hC)
  have hm := (lt_div_iff₀ (by positivity : 0 < 1 + L * V)).mp hη.2
  change S.sum _ ≤ (1 + e) * E
  change |_ - _| ≤ _ * V at hh
  linarith only [ht, (abs_le.mp hh).2, mul_le_mul_of_nonneg_right hm.le hE, mul_nonneg hp'.le hE]

end Transverse
end Drum
end
