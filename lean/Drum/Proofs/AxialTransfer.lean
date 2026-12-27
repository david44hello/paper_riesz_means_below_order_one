-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialLimit

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

abbrev TrialSpace (d : ℕ) := Submodule ℝ (Euc d → ℝ)
def Strict (V : TrialSpace d) := ∀ u ∈ V, u ≠ 0 → energy u < mass u

/-- The intermediate trial estimate at energy one on bounded sets. -/
def UnitTrialBound : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsOpen U → Bornology.IsBounded U →
    ∀ e : Euc d, ‖e‖ = 1 → ∀ V : TrialSpace d, 0 < Module.finrank ℝ V →
      V ≤ testFunctions U → Strict V →
      (Module.finrank ℝ V : ℝ) ≤ weylConst 0 d * (vol U + weighted U e 1)

theorem compact_trials {V : TrialSpace d} (hV : V ≤ testFunctions U)
    (hdim : 0 < Module.finrank ℝ V) :
    ∃ K : Set (Euc d), IsCompact K ∧ K ⊆ U ∧ V ≤ testFunctions K := by
  have hfin := Module.finite_of_finrank_pos hdim
  obtain ⟨s,hs,hspan⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hfin)
  have hmem (v) (hv : v ∈ s) : v ∈ testFunctions U :=
    hV (hspan ▸ (Submodule.subset_span hv : v ∈ Submodule.span ℝ s))
  let K := ⋃ v ∈ s, tsupport v
  refine ⟨K, hs.isCompact_biUnion (fun v hv => (hmem v hv).2.1),
    iUnion₂_subset fun v hv => (hmem v hv).2.2, ?_⟩
  rw [← hspan]
  refine Submodule.span_le.mpr fun v hv => ⟨(hmem v hv).1, (hmem v hv).2.1,?_⟩
  exact subset_iUnion₂_of_subset v hv (by rfl)

theorem unit_all (h : UnitTrialBound) (hd : 2 ≤ d) (ho : IsOpen U)
    (hf : volume U < ⊤) (he : ‖e‖ = 1) {V : TrialSpace d}
    (hV : V ≤ testFunctions U) (hdim : 0 < Module.finrank ℝ V) (hneg : Strict V) :
    (Module.finrank ℝ V : ℝ) ≤ weylConst 0 d * (vol U + weighted U e 1) := by
  obtain ⟨K,hK,hKU,hVK⟩ := compact_trials hV hdim
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball (0 : Euc d)
  have hw := weylConst_pos (le_refl (0:ℝ)) d
  rw [mul_comm,← div_le_iff₀ hw]
  apply exhaust_weighted hd ho hf
  filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
  have hs : K ⊆ cut U n := subset_inter hKU
    (hr.trans (Metric.ball_subset_ball ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))))
  rw [div_le_iff₀ hw, mul_comm]
  exact h hd (cut_open ho n) (cut_bd U n) e he V hdim
    (fun v hv => ⟨(hVK hv).1,(hVK hv).2.1,(hVK hv).2.2.trans hs⟩) hneg

def candidates (U : Set (Euc d)) (k : ℕ) :=
  {m : ℝ | ∃ V : TrialSpace d, V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧
    ∀ u ∈ V, energy u ≤ m * mass u}

/-- Nonemptiness follows from divergence at a larger index by restricting
a finite competitor. This avoids any empty-set convention for sInf. -/
theorem competitors (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (k : ℕ) :
    (candidates U k).Nonempty := by
  obtain ⟨l,hkl,hl⟩ := ((eventually_ge_atTop k).and
    ((dirichletEig0_tendsto_atTop (by omega : 1 ≤ d) hU).eventually (eventually_gt_atTop 0))).exists
  have hne : (candidates U l).Nonempty := by
    by_contra hem
    change 0 < sInf (candidates U l) at hl
    simp [Set.not_nonempty_iff_eq_empty.mp hem] at hl
  obtain ⟨m,V,hVle,hVdim,hVbd⟩ := hne
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  let B := Module.finBasisOfFinrankEq ℝ V hVdim
  let f : Fin (k + 1) → (Euc d → ℝ) := fun i => (B ⟨i.1, by omega⟩).1
  have hlin : LinearIndependent ℝ f := by
    have hB := B.linearIndependent
    have hcomp : LinearIndependent ℝ (fun i : Fin (k + 1) => B ⟨i.1, by omega⟩) :=
      hB.comp (fun i : Fin (k + 1) => (⟨i.1, by omega⟩ : Fin (l + 1))) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    exact hcomp.map' V.subtype (Submodule.ker_subtype V)
  let W : Submodule ℝ (Euc d → ℝ) := Submodule.span ℝ (Set.range f)
  have hWleV : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (B ⟨i.1, by omega⟩).2)
  have hWdim : Module.finrank ℝ W = k + 1 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  exact ⟨m,W, hWleV.trans hVle, hWdim, fun u hu => hVbd u (hWleV hu)⟩

theorem below_one (h : UnitTrialBound) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (he : ‖e‖ = 1) {k : ℕ} (hk : dirichletEig0 U k < 1) :
    ((k+1:ℕ) : ℝ) ≤ weylConst 0 d * (vol U + weighted U e 1) := by
  obtain ⟨m,⟨V,hV,hf,hb⟩,hm⟩ := exists_lt_of_csInf_lt (competitors hd hU k) hk
  rw [← hf]
  apply unit_all h hd hU.1 hU.2.2 he hV (by omega)
  intro u hu hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hsup : HasCompactSupport (fun x => (u x) ^ 2) :=
    (hV hu).2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hp : 0 < mass u :=
    ((hV hu).1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hsup (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  exact (hb u hu).trans_lt (mul_lt_of_lt_one_left hp hm)

theorem scaled (hr : 0 < r) (hU : IsFiniteVolOpen U) : IsFiniteVolOpen (dilateSet r U) := by
  have hpos := mul_pos (pow_pos hr d) hU.vol_pos
  rw [← vol_dilateSet hr U] at hpos
  refine ⟨hU.1.preimage (show Continuous (fun x : Euc d => r⁻¹ • x) by fun_prop), ?_, ?_⟩
  · exact pos_of_ne_zero fun he => by simp [vol,he] at hpos
  · exact lt_top_iff_ne_top.mpr fun he => by simp [vol,he] at hpos

theorem below (h : UnitTrialBound) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (he : ‖e‖ = 1) (hE : 0 < E) {k : ℕ} (hk : dirichletEig0 U k < E) :
    ((k+1:ℕ) : ℝ) ≤ weylConst 0 d * E ^ ((d:ℝ)/2) * (vol U + weighted U e E) := by
  have hr := Real.sqrt_pos.mpr hE
  have hlt : dirichletEig0 (dilateSet (√E) U) k < 1 := by
    rw [dirichletEig0_dilateSet hr, zpow_neg, zpow_ofNat,Real.sq_sqrt hE.le,
      inv_mul_lt_iff₀ hE,mul_one]
    exact hk
  have hv := below_one h hd (scaled hr hU) he hlt
  rw [weighted_scale U e hr,Real.sq_sqrt hE.le,vol_dilateSet hr U, ← mul_add,
    ← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hE.le,
    show (1:ℝ)/2*d = d/2 by ring] at hv
  exact hv

theorem transfer (h : UnitTrialBound) : CountPhaseInput := by
  intro d hd U ho hf e he E hE
  refine ⟨(cePlancherel ho.measurableSet hf).1, weighted_int hd ho hf e E, ?_⟩
  have hw := weylConst_pos (le_refl (0:ℝ)) d
  have heq : (dirichletCount U E : ℝ) ≤
      weylConst 0 d * E ^ ((d:ℝ)/2) * (vol U + weighted U e E) := by
    generalize hcnt : dirichletCount U E = n
    cases n with
    | zero =>
      have hnn : 0 ≤ weighted U e E :=
        integral_nonneg fun ξ => mul_nonneg (weight_bound hd _).1 (sq_nonneg _)
      have hv : 0 ≤ vol U := ENNReal.toReal_nonneg
      simp only [Nat.cast_zero]; positivity
    | succ k =>
      have hne : U.Nonempty := by
        by_contra! hem
        simp [hem,dirichletCount] at hcnt
      have hU : IsFiniteVolOpen U := ⟨ho,ho.measure_pos volume hne,hf⟩
      have hk : dirichletEig0 U k ≤ E := by
        have hh := (le_dirichletCount_iff_eig_le (by omega : 1 ≤ d) hU (E := E)
          (Nat.succ_pos k)).mp hcnt.ge
        simpa [dirichletEig] using hh
      have hc : ContinuousAt (fun t : ℝ =>
          weylConst 0 d * t ^ ((d:ℝ)/2) * (vol U + weighted U e t)) E :=
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hE.ne'))).mul
          (continuousAt_const.add (weighted_cont hd ho hf e hE))
      refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi E)) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact below h hd hU he (hE.trans ht) (hk.trans_lt ht)
  change -countGap U E ≤ weylConst 0 d * E ^ ((d:ℝ)/2) * weighted U e E
  unfold countGap
  linarith

end Axial
end Drum
end
