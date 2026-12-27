-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Recover heat content and the scalar resolvent measure on finite-volume open sets.
module
public import HeatDomain.MassLimit
public import HeatDomain.Variation
public import HeatDomain.Gain

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

theorem bounded_weights (h : RegularData U) : ∃ W, Weights U W :=
  bounded_weights_of_variation h fun _ hs e he => bounded_loss_resolvent h hs e he

/-- A single sequence of nonnegative weights works for every positive shift and time.
The increasing bounded exhaustions recover the full mass at shift zero. -/
theorem exists_weights (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (hv : volume U ≠ ⊤) :
    ∃ W, Weights U W := by
  obtain ⟨m, hm⟩ := (eventually_regular hd ho hne).exists_forall_of_atTop
  let B (n : ℕ) := sectionAt U (n + m)
  have hB (n : ℕ) : RegularData (B n) := hm (n + m) (by omega)
  choose w hw using fun n => bounded_weights (hB n)
  have hvol (n : ℕ) : vol (B n) ≤ vol U :=
    ENNReal.toReal_mono hv (measure_mono Set.inter_subset_left)
  obtain ⟨N, W, hN, _, hW, hs, htot, hlimit⟩ :=
    exists_spectral_weights w (fun n => (hw n).nonneg)
      (fun n => ⟨vol (B n), hvol n, (hw n).mass⟩)
  have htend : Tendsto (fun n => N n + m) atTop atTop :=
    (tendsto_add_atTop_nat m).comp hN.tendsto_atTop
  have htop := eigenvalue_atTop hd ho hne hv
  have hlow (k : ℕ) := eigenvalue_nonneg hd ho hne k
  have hanti (n k : ℕ) : eigenvalue U k ≤ eigenvalue (B n) k :=
    eigenvalue_mono_domain hd (hB n).isOpen (hB n).nonempty Set.inter_subset_left k
  have heig (k : ℕ) : Tendsto (fun n => eigenvalue (B n) k) atTop (𝓝 (eigenvalue U k)) :=
    (tendsto_eigenvalue hd ho hne k).comp (tendsto_add_atTop_nat m)
  have pass (f : ℝ → ℝ) (hc : ∀ x, 0 ≤ x → ContinuousAt f x)
      (hb : ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ 1)
      (ha : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (hf : Tendsto f atTop (𝓝 0))
      (A : Set (Space d) → ℝ)
      (hA : Tendsto (fun n => A (sectionAt U n)) atTop (𝓝 (A U)))
      (hstage : ∀ n, HasSum (fun k => w n k * f (eigenvalue (B n) k)) (A (B n))) :
      HasSum (fun k => W k * f (eigenvalue U k)) (A U) := by
    let g := fun n k => f (eigenvalue (B n) k)
    let G := fun k => f (eigenvalue U k)
    have hg : ∀ n k, 0 ≤ g n k ∧ g n k ≤ G k := fun n k =>
      ⟨(hb _ ((hlow k).trans (hanti n k))).1, ha _ _ (hlow k) (hanti n k)⟩
    have hl := hlimit g G G (fun k => (hc _ (hlow k)).tendsto.comp (heig k)) hg (hf.comp htop)
    dsimp only [g, B] at hl
    have hl' : Tendsto (fun n => A (sectionAt U (N n + m))) atTop (𝓝 (∑' k, W k * G k)) :=
      hl.congr (fun n => by simpa only [B] using (hstage (N n)).tsum_eq)
    have hid := tendsto_nhds_unique hl' (hA.comp htend)
    rw [← hid]
    exact (summable_test hW hs (f := G) (fun k => hb _ (hlow k))).hasSum
  have hr (a : ℝ) (ha : 0 < a) :
      HasSum (fun k => W k * (1 + a * eigenvalue U k)⁻¹) (recovered U a) := by
    refine pass (fun z => (1 + a * z)⁻¹) ?_ ?_ ?_ ?_ (fun V => recovered V a)
      (tendsto_recovered ho hv ha) (fun n => (hw n).resolvent a ha)
    · intro x hx
      fun_prop (disch := positivity)
    · exact fun z hz => ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
    · intro x y hx hy
      exact inv_anti₀ (by positivity) (by gcongr)
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop ha))
  have hmass : HasSum W (vol U) := by
    have he : vol U ≤ ∑' k, W k := by
      refine le_of_tendsto ((tendsto_vol hv).comp (tendsto_add_atTop_nat m)) ?_
      refine Eventually.of_forall fun n => volume_le_bound (hw n)
        (bounded_identification (hB n)).2.2.1 (fun a ha => ?_)
      exact (recovered_section_le ho hv ha (n+m)).trans
        (resolver_below_mass hW hs hlow ha (hr a ha))
    exact (le_antisymm htot he) ▸ hs.hasSum
  refine ⟨W, hW, hmass, hr, ?_⟩
  intro a ha
  refine pass (fun z => Real.exp (-a * z)) ?_ ?_ ?_ ?_ (fun V => ∫ w, kernelPair V a w)
    (tendsto_integral_kernelPair ho hv ha) (fun n => (hw n).heat a ha)
  · intro z _
    fun_prop
  · exact fun z hz => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hz)⟩
  · exact fun _ _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le))
  · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

theorem exists_resolution (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (hv : volume U ≠ ⊤) :
    ∃ μ, Resolves U μ := by
  obtain ⟨W, hw⟩ := exists_weights hd ho hne hv
  exact (resolution_of_weights hd ho hne hv hw).1

theorem heat_content (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (hv : volume U ≠ ⊤)
    (ht : 0 < t) : vol U - contentLoss U t = ∫ w, kernelPair U t w := by
  obtain ⟨W, hw⟩ := exists_weights hd ho hne hv
  exact (resolution_of_weights hd ho hne hv hw).2 t ht

end HeatDomain
