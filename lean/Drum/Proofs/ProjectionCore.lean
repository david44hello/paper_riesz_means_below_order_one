-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.ProjectionForm

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Drum
open Classical

namespace Projection

variable {d : ℕ} {U : Set (Euc d)} {k σ : ℝ}

/-! ## Passing from a Fourier form limit to one sequence of real tests -/

theorem squareEq (m : H d) : (∫ ξ, ‖m ξ‖ ^ 2) = ‖m‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) m m).symm

theorem Wpos (ξ : Euc d) : 0 < W ξ := by unfold W kinetic; positivity

theorem Winv (ξ : Euc d) : (W ξ)⁻¹ ≤ 1 := by
  rw [← one_div, div_le_one (Wpos ξ)]
  nlinarith [Wsq ξ, Wpos ξ, show 0 ≤ kinetic ξ from sq_nonneg _]

theorem unweightMem (m : H d) : MemLp (fun ξ => (W ξ)⁻¹ • m ξ) 2 := by
  have hm := (Lp.stronglyMeasurable m).measurable
  refine (Lp.memLp m).mono (Measurable.aestronglyMeasurable
    (by unfold W kinetic; fun_prop)) (Eventually.of_forall fun ξ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Wpos ξ)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Winv ξ)

def low (m : H d) : H d := (unweightMem m).toLp _

theorem lowEq (m : H d) :
    ∀ᵐ ξ, low m ξ = (W ξ)⁻¹ • m ξ := (unweightMem m).coeFn_toLp

theorem lowCont : Continuous (low (d := d)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro m n
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← squareEq, ← squareEq]
  apply integral_mono_ae (squareInt _) (squareInt _)
  filter_upwards [Lp.coeFn_sub (low m) (low n), Lp.coeFn_sub m n, lowEq m, lowEq n]
    with ξ hξ hξ' hm hn
  simp only [hξ, hξ', Pi.sub_apply, hm, hn, ← smul_sub]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Wpos ξ)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Winv ξ)

def value (b m : H d) (s : ℝ) :=
  ‖b - low m‖ ^ 2 + s * (‖m‖ ^ 2 - ‖low m‖ ^ 2)

theorem valueCont (b : H d) (s : ℝ) : Continuous (fun m => value b m s) := by
  have h : Continuous (low (d := d)) := lowCont
  unfold value
  fun_prop

theorem valueEq {b m : H d} {f : Euc d → ℂ} (hb : ∀ᵐ ξ, b ξ = P U ξ)
    (hm : encodes m f) (s : ℝ) :
    Integrable (radialCost U f (fun p => s*p^2)) ∧
    (∫ ξ, radialCost U f (fun p => s*p^2) ξ) = value b m s := by
  let g := fun ξ => ‖(b - low m) ξ‖ ^ 2 + s * (‖m ξ‖ ^ 2 - ‖low m ξ‖ ^ 2)
  have hi : Integrable (fun ξ => ‖m ξ‖ ^ 2 - ‖low m ξ‖ ^ 2) :=
    (squareInt m).sub (squareInt (low m))
  have hg : Integrable g := (squareInt (b-low m)).add (hi.const_mul _)
  have he : g =ᵐ[volume] radialCost U f (fun p => s*p^2) := by
    filter_upwards [hb, hm, lowEq m, Lp.coeFn_sub b (low m)] with ξ hb' hm' hξ hdiff
    have hf : low m ξ = f ξ := by rw [hξ, hm', inv_smul_smul₀ (Wpos ξ).ne']
    change ‖(b-low m) ξ‖ ^ 2 + s * (‖m ξ‖ ^ 2 - ‖low m ξ‖ ^ 2) =
      ‖P U ξ - f ξ‖ ^ 2 + s * kinetic ξ * ‖f ξ‖ ^ 2
    rw [hdiff, Pi.sub_apply, hb', hf, hm', Wnorm]
    ring
  refine ⟨hg.congr he, (integral_congr_ae he.symm).trans ?_⟩
  unfold g value
  rw [integral_add (squareInt _) (hi.const_mul _), integral_const_mul,
    integral_sub (squareInt _) (squareInt _), squareEq, squareEq, squareEq]

open scoped FourierTransform in
def testHat (v : Euc d → ℝ) : Euc d → ℂ := 𝓕 (fun x => (v x : ℂ))

def coreSet (U : Set (Euc d)) : Set (H d) :=
  {m | ∃ v ∈ testFunctions U, encodes m (testHat v)}

/-- Plancherel for the error and gradient of a single real core test. -/
def CorePlancherel (U : Set (Euc d)) : Prop :=
  ∀ v ∈ testFunctions U, ∀ s : ℝ,
    cost U s v = ∫ ξ, radialCost U (testHat v) (fun p => s*p^2) ξ

theorem approximation {M : Submodule ℝ (H d)} {u : Euc d → ℂ}
    (hc : CorePlancherel U) (hdense : (M : Set (H d)) ⊆ closure (coreSet U))
    (hu : belongs M.topologicalClosure u) (hP : Measurable (P U))
    (hpi : Integrable (fun ξ => ‖P U ξ‖ ^ 2)) :
    ∃ v : ℕ → Euc d → ℝ, (∀ n, v n ∈ testFunctions U) ∧ ∀ s : ℝ, 0 < s →
      Integrable (radialCost U u (fun p => s*p^2)) ∧
      Tendsto (fun n => cost U s (v n)) atTop
        (𝓝 (∫ ξ, radialCost U u (fun p => s*p^2) ξ)) := by
  obtain ⟨m, hm, he⟩ := hu
  have hb : MemLp (P U) 2 := (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mpr hpi
  let b := hb.toLp _
  have hb' : ∀ᵐ ξ, b ξ = P U ξ := hb.coeFn_toLp
  have hcl : m ∈ closure (coreSet U) := closure_minimal hdense isClosed_closure hm
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  change ∀ n, ∃ v ∈ testFunctions U, encodes (g n) (testHat v) at hg
  choose v hv hv' using hg
  refine ⟨v, hv, ?_⟩
  intro s _
  obtain ⟨hi, hval⟩ := valueEq hb' he s
  refine ⟨hi, ?_⟩
  rw [hval]
  have hcost (n : ℕ) : cost U s (v n) = value b (g n) s :=
    (hc (v n) (hv n) s).trans (valueEq hb' (hv' n) s).2
  simp_rw [hcost]
  exact ((valueCont b s).tendsto m).comp hlim

end Projection

end Drum
end
