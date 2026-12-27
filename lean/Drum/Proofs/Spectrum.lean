-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Drum.Defs.Claims
@[expose] public section

open MeasureTheory Set Filter Topology Classical
open scoped ENNReal ContDiff Matrix FourierTransform Pointwise

noncomputable section

namespace Drum

/-! ## 1. Basic volume and openness lemmas -/

/-- Every bounded open set of positive measure has positive finite volume. -/
theorem IsBoundedPosOpen.isFiniteVolOpen {d : ℕ} {U : Set (Euc d)} (hU : IsBoundedPosOpen U) :
    IsFiniteVolOpen U :=
  ⟨hU.1, hU.2.2, hU.2.1.measure_lt_top⟩

/-- Volume is positive for `IsFiniteVolOpen`. -/
theorem IsFiniteVolOpen.vol_pos {d : ℕ} {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    0 < vol U :=
  ENNReal.toReal_pos (ne_of_gt hU.2.1) (ne_of_lt hU.2.2)

/-- Volume of a dilated set `r U`: `|r U| = r^d |U|` for `r > 0`. -/
theorem vol_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) :
    vol (dilateSet r U) = r ^ d * vol U := by
  unfold vol dilateSet
  have h := Measure.addHaar_preimage_smul (volume : Measure (Euc d)) (inv_ne_zero (ne_of_gt hr)) U
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr d)] at h
  change (volume ((fun x : Euc d => r⁻¹ • x) ⁻¹' U)).toReal = r ^ d * (volume U).toReal
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (pow_pos hr d))]

/-- Volume of a translated set `U + y`: `|U + y| = |U|`. -/
theorem vol_translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) :
    vol (translateSet U y) = vol U := by
  unfold vol translateSet
  have heq : {x : Euc d | x - y ∈ U} = (fun x : Euc d => x + (-y)) ⁻¹' U := by
    ext x; simp [sub_eq_add_neg]
  rw [heq, measure_preimage_add_right]

/-! ## 2. Nonnegativity, nonemptiness of variational sets, monotonicity, and symmetries -/

/-- Every Dirichlet eigenvalue `dirichletEig0 U k` is nonnegative. -/
theorem dirichletEig0_nonneg {d : ℕ} (U : Set (Euc d)) (k : ℕ) :
    0 ≤ dirichletEig0 U k := by
  unfold dirichletEig0
  apply Real.sInf_nonneg
  rintro m ⟨V, hVle, hVdim, hVbd⟩
  have hne : V ≠ ⊥ := by
    intro h; rw [h] at hVdim; simp at hVdim
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨u, huV, hu_ne0⟩
  rcases hVle huV with ⟨hu_sm, hu_supp, _⟩
  rcases Function.ne_iff.mp hu_ne0 with ⟨x0, hx0⟩
  have hsupp2 : HasCompactSupport (fun x => (u x) ^ 2) :=
    hu_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hmass_pos : 0 < mass u :=
    (hu_sm.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hsupp2 (fun _ => sq_nonneg _) (pow_ne_zero 2 hx0)
  have henergy_nn : 0 ≤ energy u :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [hVbd u huV]

private lemma eigSet_bddBelow {d : ℕ} (U : Set (Euc d)) (k : ℕ) :
    BddBelow {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
      V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u} := by
  refine ⟨0, ?_⟩
  rintro m ⟨V, hVle, hVdim, hVbd⟩
  have hne : V ≠ ⊥ := by
    intro h; rw [h] at hVdim; simp at hVdim
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨u, huV, hu_ne0⟩
  rcases hVle huV with ⟨hu_sm, hu_supp, _⟩
  rcases Function.ne_iff.mp hu_ne0 with ⟨x0, hx0⟩
  have hsupp2 : HasCompactSupport (fun x => (u x) ^ 2) :=
    hu_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hmass_pos : 0 < mass u :=
    (hu_sm.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hsupp2 (fun _ => sq_nonneg _) (pow_ne_zero 2 hx0)
  have henergy_nn : 0 ≤ energy u :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [hVbd u huV]

/-- Every nonempty open set in `ℝ^d` (`d ≥ 1`) admits a `(k + 1)`-dimensional subspace of
`testFunctions U` with finite Rayleigh quotient bound (built from disjoint bump functions). -/
lemma eigSet_nonempty {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hopen : IsOpen U) (hne : U.Nonempty) (k : ℕ) :
    {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
      V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}.Nonempty := by
  rcases hne with ⟨x0, hx0⟩
  rcases Metric.isOpen_iff.mp hopen x0 hx0 with ⟨r, hr, hball⟩
  let e0 : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let δ : ℝ := r / (8 * ((k + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  let c : Fin (k + 1) → Euc d := fun i =>
    x0 + (((i.1 : ℝ) * r) / (2 * ((k + 1 : ℕ) : ℝ))) • e0
  let bump : ∀ i : Fin (k + 1), ContDiffBump (c i) := fun i =>
    ⟨δ / 2, δ, by linarith, by linarith⟩
  let b : Fin (k + 1) → (Euc d → ℝ) := fun i => bump i
  have hsupp_sub : ∀ i : Fin (k + 1), tsupport (b i) ⊆ U := by
    intro i x hx
    rw [(bump i).tsupport_eq] at hx
    apply hball
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hx ⊢
    have hci : dist (c i) x0 < r / 2 := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have hi : (i.1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    have hδr : δ < r / 2 := by
      dsimp only [δ]
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith [dist_triangle x (c i) x0]
  have hdisj_balls : ∀ i j : Fin (k + 1), i ≠ j →
      Disjoint (Metric.closedBall (c i) δ) (Metric.closedBall (c j) δ) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    simp only [Metric.mem_closedBall] at hxi hxj
    have hcdist : r / (2 * ((k + 1 : ℕ) : ℝ)) ≤ dist (c i) (c j) := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he0_norm, mul_one,
        Real.norm_eq_abs, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))]
      have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsucc : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          push_cast at hsucc; rw [abs_of_neg (by linarith)]; linarith
        · have hsucc : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          push_cast at hsucc; rw [abs_of_pos (by linarith)]; linarith
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2δ : 2 * δ < r / (2 * ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [δ]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htri := dist_triangle (c i) x (c j)
    rw [dist_comm (c i) x] at htri
    linarith
  have hb_diag : ∀ i j : Fin (k + 1), b i (c j) = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; exact (bump i).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    · by_contra hne0
      have hmem : c j ∈ tsupport (b i) := subset_tsupport _ (Function.mem_support.mpr hne0)
      rw [(bump i).tsupport_eq] at hmem
      exact Set.disjoint_left.mp (hdisj_balls i j hij) hmem (Metric.mem_closedBall_self (le_of_lt hδ))
  have hlin : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval := congrFun hg (c i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hb_diag] at hval
    simpa using hval
  let V : Submodule ℝ (Euc d → ℝ) := Submodule.span ℝ (Set.range b)
  have hVle : V ≤ testFunctions U := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact ⟨(bump i).contDiff, (bump i).hasCompactSupport, hsupp_sub i⟩)
  have hVdim : Module.finrank ℝ V = k + 1 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hmass_pos : ∀ i : Fin (k + 1), 0 < mass (b i) := fun i => by
    unfold mass
    have hsupp : HasCompactSupport fun x => (b i x) ^ 2 :=
      (bump i).hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hne : (b i (c i)) ^ 2 ≠ 0 := by rw [hb_diag i i, if_pos rfl]; norm_num
    exact ((bump i).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp
      (fun _ => sq_nonneg _) hne
  let m : ℝ := ∑ i : Fin (k + 1), energy (b i) / mass (b i)
  have hdiv_nn : ∀ j : Fin (k + 1), 0 ≤ energy (b j) / mass (b j) := fun j =>
    div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (le_of_lt (hmass_pos j))
  have hm_ge : ∀ i : Fin (k + 1), energy (b i) ≤ m * mass (b i) := fun i =>
    (div_le_iff₀ (hmass_pos i)).mp
      (Finset.single_le_sum (f := fun j => energy (b j) / mass (b j))
        (fun j _ => hdiv_nn j) (Finset.mem_univ i))
  refine ⟨m, V, hVle, hVdim, ?_⟩
  intro u hu
  rw [Submodule.mem_span_range_iff_exists_fun] at hu
  rcases hu with ⟨a, rfl⟩
  have hdisj_val : ∀ x : Euc d, ∀ i j : Fin (k + 1), i ≠ j → b i x * b j x = 0 := by
    intro x i j hij; by_contra hne0
    have hi : x ∈ Metric.closedBall (c i) δ := by
      rw [← (bump i).tsupport_eq]; exact subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hne0))
    have hj : x ∈ Metric.closedBall (c j) δ := by
      rw [← (bump j).tsupport_eq]; exact subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hne0))
    exact Set.disjoint_left.mp (hdisj_balls i j hij) hi hj
  have hpd_zero : ∀ (l : Fin d) (i : Fin (k + 1)) (x : Euc d),
      x ∉ Metric.closedBall (c i) δ → pd l (b i) x = 0 := by
    intro l i x hx
    have hopen' : IsOpen (Metric.closedBall (c i) δ)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hev : b i =ᶠ[𝓝 x] (fun _ : Euc d => (0 : ℝ)) := by
      filter_upwards [hopen'.mem_nhds hx] with y hy
      by_contra hne0
      have hmem : y ∈ tsupport (b i) := subset_tsupport _ (Function.mem_support.mpr hne0)
      rw [(bump i).tsupport_eq] at hmem; exact hy hmem
    unfold pd; rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hdisj_pd : ∀ (l : Fin d) (x : Euc d) (i j : Fin (k + 1)), i ≠ j →
      pd l (b i) x * pd l (b j) x = 0 := by
    intro l x i j hij
    by_cases hxi : x ∈ Metric.closedBall (c i) δ
    · rw [hpd_zero l j x (fun h => Set.disjoint_left.mp (hdisj_balls i j hij) hxi h), mul_zero]
    · rw [hpd_zero l i x hxi, zero_mul]
  have hpd_lin : ∀ (l : Fin d) (x : Euc d),
      pd l (∑ i : Fin (k + 1), a i • b i) x = ∑ i : Fin (k + 1), a i * pd l (b i) x := by
    intro l x; unfold pd
    have hdb : ∀ i : Fin (k + 1), DifferentiableAt ℝ (b i) x := fun i =>
      ((bump i).contDiff (n := 1) |>.differentiable (by norm_num)).differentiableAt
    have hsum_fn : (∑ i : Fin (k + 1), a i • b i) = fun y => ∑ i : Fin (k + 1), a i • b i y := by
      ext y; simp
    have hdiff_s : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        DifferentiableAt ℝ (fun y => a i • b i y) x := fun i _ => (hdb i).const_smul (a i)
    have hclm_sum : ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) → Euc d →L[ℝ] ℝ) (v : Euc d),
        (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := fun s f v => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih => simp [Finset.sum_cons, ih]
    rw [hsum_fn, fderiv_fun_sum hdiff_s, hclm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => a i • b i y) = a i • b i from rfl, fderiv_const_smul (hdb i)]
    rfl
  have hmass_eq : mass (∑ i : Fin (k + 1), a i • b i) = ∑ i : Fin (k + 1), a i ^ 2 * mass (b i) := by
    unfold mass
    have hfun : (fun x => ((∑ i : Fin (k + 1), a i • b i) x) ^ 2) =
        fun x => ∑ i : Fin (k + 1), a i ^ 2 * (b i x) ^ 2 := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_eq_single i
        (fun j _ hji => by
          have h1 : a i * b i x * (a j * b j x) = a i * a j * (b i x * b j x) := by ring
          rw [h1, hdisj_val x i j hji.symm, mul_zero])
        (fun hi => (hi (Finset.mem_univ i)).elim)).trans ?_
      ring
    have hint_m : ∀ i : Fin (k + 1), Integrable fun x => a i ^ 2 * (b i x) ^ 2 := fun i => by
      have hsupp : HasCompactSupport (fun x => (b i x) ^ 2) :=
        (bump i).hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
      exact (((bump i).continuous.pow 2).integrable_of_hasCompactSupport hsupp).const_mul _
    rw [hfun, integral_finsetSum _ fun i _ => hint_m i]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have henergy_eq : energy (∑ i : Fin (k + 1), a i • b i) = ∑ i : Fin (k + 1), a i ^ 2 * energy (b i) := by
    unfold energy
    have hfun : (fun x => gradSq (∑ i : Fin (k + 1), a i • b i) x) =
        fun x => ∑ i : Fin (k + 1), a i ^ 2 * gradSq (b i) x := by
      ext x; unfold gradSq; simp_rw [hpd_lin]
      have hinner : ∀ l : Fin d, (∑ i : Fin (k + 1), a i * pd l (b i) x) ^ 2 =
          ∑ i : Fin (k + 1), a i ^ 2 * (pd l (b i) x) ^ 2 := by
        intro l; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_eq_single i
          (fun j _ hji => by
            have h1 : a i * pd l (b i) x * (a j * pd l (b j) x) =
                a i * a j * (pd l (b i) x * pd l (b j) x) := by ring
            rw [h1, hdisj_pd l x i j hji.symm, mul_zero])
          (fun hi => (hi (Finset.mem_univ i)).elim)).trans ?_
        ring
      simp_rw [hinner]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have hint_e : ∀ i : Fin (k + 1), Integrable fun x => a i ^ 2 * gradSq (b i) x := fun i => by
      apply Integrable.const_mul; apply integrable_finsetSum; intro l _
      have hcont_pd : Continuous (pd l (b i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).continuous.comp
          (((bump i).contDiff (n := 1)).continuous_fderiv (by simp))
      have hsupp_pd : HasCompactSupport (fun x => (pd l (b i) x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c i) δ) fun x hx => by
          by_contra hnot; exact hx (by change (pd l (b i) x) ^ 2 = 0; rw [hpd_zero l i x hnot]; norm_num)
      exact (hcont_pd.pow 2).integrable_of_hasCompactSupport hsupp_pd
    rw [hfun, integral_finsetSum _ fun i _ => hint_e i]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [henergy_eq, hmass_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc a i ^ 2 * energy (b i) ≤ a i ^ 2 * (m * mass (b i)) := mul_le_mul_of_nonneg_left (hm_ge i) (sq_nonneg _)
    _ = m * (a i ^ 2 * mass (b i)) := by ring

/-- `dirichletEig0 U` is monotone nondecreasing in `k` on nonempty open sets. -/
theorem dirichletEig0_mono {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hopen : IsOpen U) (hne : U.Nonempty) :
    Monotone (dirichletEig0 U) := by
  intro k l hkl
  unfold dirichletEig0
  refine csInf_le_csInf (eigSet_bddBelow U k) (eigSet_nonempty hd hopen hne l) ?_
  rintro m ⟨V, hVle, hVdim, hVbd⟩
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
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
  exact ⟨W, hWleV.trans hVle, hWdim, fun u hu => hVbd u (hWleV hu)⟩

/-- Domain anti-monotonicity: `U₁ ⊆ U₂ → λ_k(U₂) ≤ λ_k(U₁)` for nonempty open `U₁`. -/
theorem dirichletEig0_anti_domain {d : ℕ} (hd : 1 ≤ d) {U1 U2 : Set (Euc d)}
    (h1 : IsOpen U1) (hne : U1.Nonempty) (hsub : U1 ⊆ U2) (k : ℕ) :
    dirichletEig0 U2 k ≤ dirichletEig0 U1 k := by
  unfold dirichletEig0
  refine csInf_le_csInf (eigSet_bddBelow U2 k) (eigSet_nonempty hd h1 hne k) ?_
  rintro m ⟨V, hVle, hVdim, hVbd⟩
  have htf : testFunctions U1 ≤ testFunctions U2 := fun u ⟨hu1, hu2, hu3⟩ => ⟨hu1, hu2, hu3.trans hsub⟩
  exact ⟨V, hVle.trans htf, hVdim, hVbd⟩

/-- Transport of variational competitors under a smooth bijection `g` with inverse `g'`. -/
private theorem eigSet_transport {d : ℕ} {g g' : Euc d → Euc d}
    (hl : ∀ x, g' (g x) = x) (hr : ∀ x, g (g' x) = x)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hg' : Continuous g')
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : Set (Euc d)} (hAB : ∀ x, g x ∈ A → x ∈ B)
    (hm : ∀ u ∈ testFunctions A, mass (u ∘ g) = a * mass u)
    (he : ∀ u ∈ testFunctions A, energy (u ∘ g) = a * (b * energy u))
    {k : ℕ} {m : ℝ}
    (h : ∃ V : Submodule ℝ (Euc d → ℝ), V ≤ testFunctions A ∧ Module.finrank ℝ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u) :
    ∃ V : Submodule ℝ (Euc d → ℝ), V ≤ testFunctions B ∧ Module.finrank ℝ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ (b * m) * mass u := by
  rcases h with ⟨V, hV, hf, hq⟩
  let e : Euc d ≃ₜ Euc d :=
    { toFun := g, invFun := g', left_inv := hl, right_inv := hr,
      continuous_toFun := hg.continuous, continuous_invFun := hg' }
  let L : (Euc d → ℝ) ≃ₗ[ℝ] (Euc d → ℝ) :=
    { toFun := fun u x => u (g x), invFun := fun u x => u (g' x),
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun u => funext fun x => congrArg u (hr x),
      right_inv := fun u => funext fun x => congrArg u (hl x) }
  refine ⟨V.map (L : (Euc d → ℝ) →ₗ[ℝ] (Euc d → ℝ)), ?_,
    (LinearEquiv.finrank_map_eq L V).trans hf, ?_⟩
  · intro v hv
    rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases hV hu with ⟨h1, h2, h3⟩
    exact ⟨h1.comp hg, h2.comp_homeomorph e, fun x hx =>
      hAB x (h3 (tsupport_comp_subset_preimage u hg.continuous hx))⟩
  · intro v hv
    rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
    change energy (u ∘ g) ≤ (b * m) * mass (u ∘ g)
    rw [hm u (hV hu), he u (hV hu)]
    calc a * (b * energy u) ≤ a * (b * (m * mass u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hq u hu) hb) ha
      _ = (b * m) * (a * mass u) := by ring

/-- Exact `dirichletEig0` scaling from two-sided competitor transport (works unconditionally,
including empty sets or `d = 0`). -/
private theorem dirichletEig0_eq_of_transport {d : ℕ} {g g' : Euc d → Euc d}
    (hl : ∀ x, g' (g x) = x) (hr : ∀ x, g (g' x) = x)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hg' : ContDiff ℝ (∞ : WithTop ℕ∞) g')
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A B : Set (Euc d)} (hAB : ∀ x, g x ∈ A ↔ x ∈ B)
    (hm : ∀ u ∈ testFunctions A, mass (u ∘ g) = a * mass u)
    (he : ∀ u ∈ testFunctions A, energy (u ∘ g) = a * (b * energy u))
    (hm' : ∀ u ∈ testFunctions B, mass (u ∘ g') = a⁻¹ * mass u)
    (he' : ∀ u ∈ testFunctions B, energy (u ∘ g') = a⁻¹ * (b⁻¹ * energy u))
    (k : ℕ) :
    dirichletEig0 B k = b * dirichletEig0 A k := by
  unfold dirichletEig0
  have hset : {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
      V ≤ testFunctions B ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u} =
      b • {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
      V ≤ testFunctions A ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u} := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro hB
      refine ⟨b⁻¹ * m, ?_, mul_inv_cancel_left₀ (ne_of_gt hb) m⟩
      exact eigSet_transport hr hl hg' hg.continuous (inv_nonneg.mpr (le_of_lt ha))
        (inv_nonneg.mpr (le_of_lt hb))
        (fun x hx => by rw [← hAB (g' x), hr x] at hx; exact hx) hm' he' hB
    · rintro ⟨m0, hA, rfl⟩
      exact eigSet_transport hl hr hg hg'.continuous (le_of_lt ha) (le_of_lt hb)
        (fun x hx => (hAB x).mp hx) hm he hA
  rw [hset, Real.sInf_smul_of_nonneg (le_of_lt hb), smul_eq_mul]

/-- Translation invariance of Dirichlet eigenvalues: `λ_k(U + y) = λ_k(U)`. -/
theorem dirichletEig0_translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) (k : ℕ) :
    dirichletEig0 (translateSet U y) k = dirichletEig0 U k := by
  have hm_shift : ∀ (z : Euc d) (u : Euc d → ℝ), mass (u ∘ fun x => x + z) = 1 * mass u := by
    intro z u; unfold mass; rw [one_mul]
    exact MeasureTheory.integral_add_right_eq_self (μ := volume) (fun x => (u x) ^ 2) z
  have he_shift : ∀ (z : Euc d) (u : Euc d → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) u → energy (u ∘ fun x => x + z) = 1 * (1 * energy u) := by
    intro z u hu; unfold energy; rw [one_mul, one_mul]
    have hgrad : ∀ x : Euc d, gradSq (u ∘ fun w => w + z) x = gradSq u (x + z) := by
      intro x; unfold gradSq pd
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : fderiv ℝ (fun w => u (w + z)) x = fderiv ℝ u (x + z) := by
        simpa using fderiv_comp_add_right z (f := u) (x := x)
      rw [show (u ∘ fun w => w + z) = fun w => u (w + z) from rfl, hd]
    simp_rw [hgrad]
    exact MeasureTheory.integral_add_right_eq_self (μ := volume) (gradSq u) z
  have hres := dirichletEig0_eq_of_transport (g := fun x => x + (-y)) (g' := fun x => x + y)
    (fun x => by abel) (fun x => by abel)
    (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
    zero_lt_one zero_lt_one (A := U) (B := translateSet U y)
    (fun x => by simp [translateSet, sub_eq_add_neg])
    (fun u _ => hm_shift (-y) u) (fun u hu => he_shift (-y) u hu.1)
    (fun u _ => by rw [inv_one]; exact hm_shift y u)
    (fun u hu => by rw [inv_one]; exact he_shift y u hu.1) k
  simpa using hres

/-- Dilation scaling of Dirichlet eigenvalues: `λ_k(r U) = r^{-2} λ_k(U)` for `r > 0`. -/
theorem dirichletEig0_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) (k : ℕ) :
    dirichletEig0 (dilateSet r U) k = r ^ (-2 : ℤ) * dirichletEig0 U k := by
  have hm_dil : ∀ {s : ℝ} (hs : 0 < s) (u : Euc d → ℝ),
      mass (u ∘ fun x => s⁻¹ • x) = s ^ d * mass u := by
    intro s hs u; unfold mass
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d))
      (fun x => (u x) ^ 2) (le_of_lt hs)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
    exact h
  have he_dil : ∀ {s : ℝ} (hs : 0 < s) (u : Euc d → ℝ),
      energy (u ∘ fun x => s⁻¹ • x) = s ^ d * (s⁻¹ ^ 2 * energy u) := by
    intro s hs u; unfold energy
    have hgrad : ∀ x : Euc d, gradSq (u ∘ fun w => s⁻¹ • w) x = s⁻¹ ^ 2 * gradSq u (s⁻¹ • x) := by
      intro x; unfold gradSq pd
      rw [Finset.mul_sum]
      have hfd : fderiv ℝ (fun w => u (s⁻¹ • w)) x = s⁻¹ • fderiv ℝ u (s⁻¹ • x) :=
        fderiv_comp_smul s⁻¹
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((fderiv ℝ (fun w => u (s⁻¹ • w)) x) (EuclideanSpace.single i 1)) ^ 2 = _
      rw [hfd]
      change (s⁻¹ * (fderiv ℝ u (s⁻¹ • x)) (EuclideanSpace.single i 1)) ^ 2 = _
      rw [mul_pow]
    simp_rw [hgrad, integral_const_mul]
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d))
      (gradSq u) (le_of_lt hs)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
    rw [h]; ring
  have hres := dirichletEig0_eq_of_transport (g := fun x => r⁻¹ • x) (g' := fun x => (r⁻¹)⁻¹ • x)
    (fun x => by rw [inv_inv, smul_inv_smul₀ (ne_of_gt hr)])
    (fun x => by rw [inv_inv, inv_smul_smul₀ (ne_of_gt hr)])
    ((contDiff_const (c := r⁻¹)).smul contDiff_id)
    ((contDiff_const (c := (r⁻¹)⁻¹)).smul contDiff_id)
    (pow_pos hr d) (pow_pos (inv_pos.mpr hr) 2)
    (A := U) (B := dilateSet r U) (fun x => Iff.rfl)
    (fun u _ => hm_dil hr u) (fun u _ => he_dil hr u)
    (fun u _ => by rw [← inv_pow]; exact hm_dil (inv_pos.mpr hr) u)
    (fun u _ => by
      have h1 : (r ^ d)⁻¹ = (r⁻¹) ^ d := (inv_pow r d).symm
      have h2 : (r⁻¹ ^ 2)⁻¹ = (r⁻¹)⁻¹ ^ 2 := by rw [inv_inv, inv_pow, inv_inv]
      rw [h1, h2]; exact he_dil (inv_pos.mpr hr) u) k
  rw [hres]
  congr 1
  rw [zpow_neg, zpow_two, inv_pow, sq]

/-! ## 3. Plancherel / Bessel momentum bound and eigenvalue divergence `λ_k(U) → ∞` -/

def toC {d : ℕ} (u : Euc d → ℝ) : Euc d → ℂ := fun x => (u x : ℂ)

private def ipC {d : ℕ} (f g : Euc d → ℂ) : ℂ := ∫ x : Euc d, starRingEnd ℂ (f x) * g x

def kin {d : ℕ} (ξ : Euc d) : ℝ := (2 * Real.pi * ‖ξ‖) ^ 2

private def seaEnergy (d : ℕ) (θ : ℝ) : ℝ := ∫ ξ : Euc d, max (θ - kin ξ) 0

private lemma toC_smooth {d : ℕ} {u : Euc d → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (toC u) :=
  Complex.ofRealCLM.contDiff.comp hu

private lemma toC_compact {d : ℕ} {u : Euc d → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (toC u) :=
  hu.comp_left (g := Complex.ofRealCLM) (map_zero _)

lemma toC_integrable {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    Integrable (toC u) volume :=
  (toC_smooth hu.1).continuous.integrable_of_hasCompactSupport (toC_compact hu.2.1)

lemma toC_memLp {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    MemLp (toC u) 2 volume :=
  (toC_smooth hu.1).continuous.memLp_of_hasCompactSupport (toC_compact hu.2.1)

lemma toLp_fourier_ae_core {d : ℕ} {f : Euc d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc d)) Real.continuous_fourierChar
      continuous_inner h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hcont.locallyIntegrable ?_
  intro g hg hgs
  let G : SchwartzMap (Euc d) ℂ :=
    (hgs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = ((g x : ℝ) : ℂ) := fun _ => rfl
  have k := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h2.toLp f)) G
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at k
  have hflip : ∫ ξ, 𝓕 (G : Euc d → ℂ) ξ • f ξ = ∫ x, G x • 𝓕 f x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euc d))
      (μ := (volume : Measure (Euc d))) (ν := (volume : Measure (Euc d)))
      Real.continuous_fourierChar continuous_inner G.integrable h1
    rw [flip_innerₗ] at h; exact h
  have e1 : ∫ x, g x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) x =
      ∫ x, G x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) x := by
    simp only [hG, Complex.real_smul, smul_eq_mul]
  have e2 : ∫ x, (𝓕 G : SchwartzMap (Euc d) ℂ) x • (h2.toLp f : Lp ℂ 2 (volume : Measure (Euc d))) x =
      ∫ x, 𝓕 (G : Euc d → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e3 : ∫ x, G x • 𝓕 f x = ∫ x, g x • 𝓕 f x := by
    simp only [hG, Complex.real_smul, smul_eq_mul]
  exact e1.trans (k.symm.trans (e2.trans (hflip.trans e3)))

lemma plancherel_core {d : ℕ} {f : Euc d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hae := toLp_fourier_ae_core h1 h2
  have hmem : MemLp (𝓕 f) 2 := MemLp.ae_eq hae (Lp.memLp _)
  have hip : ∀ {a b : Euc d → ℂ} (A B : Lp ℂ 2 (volume : Measure (Euc d))),
      (A : Euc d → ℂ) =ᵐ[volume] a → (B : Euc d → ℂ) =ᵐ[volume] b → inner ℂ A B = ipC a b := by
    intro a b A B hA hB
    refine (L2.inner_def (𝕜 := ℂ) A B).trans ?_
    unfold ipC
    refine integral_congr_ae ?_
    filter_upwards [hA, hB] with x hx hy
    rw [hx, hy]; exact RCLike.inner_apply' _ _
  have hself : ∀ h : Euc d → ℂ, ipC h h = ((∫ x, ‖h x‖ ^ 2 : ℝ) : ℂ) := fun h => by
    rw [← integral_complex_ofReal]; unfold ipC
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  have heqC : ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    calc ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)
        = ipC (𝓕 f) (𝓕 f) := (hself _).symm
      _ = inner ℂ (𝓕 (h2.toLp f)) (𝓕 (h2.toLp f)) := (hip _ _ hae hae).symm
      _ = inner ℂ (h2.toLp f) (h2.toLp f) := Lp.inner_fourier_eq _ _
      _ = ipC f f := hip _ _ h2.coeFn_toLp h2.coeFn_toLp
      _ = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := hself f
  exact ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem,
    Complex.ofReal_injective heqC⟩

private lemma fourier_pd_core {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ}
    (hu : u ∈ testFunctions U) (i : Fin d) (ξ : Euc d) :
    𝓕 (toC (pd i u)) ξ = (2 * Real.pi * ξ i * Complex.I) * 𝓕 (toC u) ξ := by
  have hi : Integrable (toC u) := toC_integrable hu
  have hd : Differentiable ℝ (toC u) := (toC_smooth hu.1).differentiable (by simp)
  have hf' : Integrable (fderiv ℝ (toC u)) :=
    ((toC_smooth hu.1).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((toC_compact hu.2.1).fderiv ℝ)
  have hpd_eq : toC (pd i u) = fun x => fderiv ℝ (toC u) x (EuclideanSpace.single i 1) := by
    ext x; unfold toC pd
    have h1 : fderiv ℝ (Complex.ofRealCLM ∘ u) x = Complex.ofRealCLM.comp (fderiv ℝ u x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hu.1.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
    change Complex.ofRealCLM (fderiv ℝ u x (EuclideanSpace.single i 1)) = _
    rw [show (fun x => (u x : ℂ)) = Complex.ofRealCLM ∘ u from rfl, h1]
    rfl
  rw [hpd_eq]
  have e : 𝓕 (fun x => fderiv ℝ (toC u) x (EuclideanSpace.single i 1)) ξ =
      𝓕 (fderiv ℝ (toC u)) ξ (EuclideanSpace.single i (1 : ℝ)) :=
    (Real.fourier_continuousLinearMap_apply (f := fderiv ℝ (toC u))
      (a := EuclideanSpace.single i (1 : ℝ)) (v := ξ) hf').symm
  have hin : innerSL ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i :=
    (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  rw [e, Real.fourier_fderiv hi hd hf', VectorFourier.fourierSMulRight_apply]
  refine (congrArg (fun r : ℝ => -(2 * (Real.pi : ℂ) * Complex.I) • (r • 𝓕 (toC u) ξ))
    (congrArg Neg.neg hin)).trans ?_
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]; ring

lemma mass_eq_fourier {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ}
    (hu : u ∈ testFunctions U) :
    Integrable (fun ξ => ‖𝓕 (toC u) ξ‖ ^ 2) ∧ mass u = ∫ ξ, ‖𝓕 (toC u) ξ‖ ^ 2 := by
  have h := plancherel_core (toC_integrable hu) (toC_memLp hu)
  refine ⟨h.1, ?_⟩
  rw [h.2]; unfold mass toC
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma tsupport_pd_subset {d : ℕ} (i : Fin d) (u : Euc d → ℝ) :
    tsupport (pd i u) ⊆ tsupport u := by
  intro x hx
  by_contra hnot
  have hev : u =ᶠ[𝓝 x] (fun _ : Euc d => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
    by_contra hne0; exact hy (subset_tsupport u (Function.mem_support.mpr hne0))
  have hev_pd : pd i u =ᶠ[𝓝 x] (fun _ : Euc d => (0 : ℝ)) := by
    filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
    unfold pd; rw [hy, fderiv_const_apply]; simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev_pd) hx

lemma energy_eq_fourier {d : ℕ} {U : Set (Euc d)} {u : Euc d → ℝ}
    (hu : u ∈ testFunctions U) :
    Integrable (fun ξ => kin ξ * ‖𝓕 (toC u) ξ‖ ^ 2) ∧
      energy u = ∫ ξ, kin ξ * ‖𝓕 (toC u) ξ‖ ^ 2 := by
  have hpd_tf : ∀ i : Fin d, pd i u ∈ testFunctions U := fun i => by
    refine ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const,
      hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1), (tsupport_pd_subset i u).trans hu.2.2⟩
  have hpl : ∀ i : Fin d, Integrable (fun ξ => ‖𝓕 (toC (pd i u)) ξ‖ ^ 2) ∧
      ∫ ξ, ‖𝓕 (toC (pd i u)) ξ‖ ^ 2 = ∫ x, (pd i u x) ^ 2 := fun i => by
    have h := plancherel_core (toC_integrable (hpd_tf i)) (toC_memLp (hpd_tf i))
    refine ⟨h.1, h.2.trans (integral_congr_ae (ae_of_all _ fun x => ?_))⟩
    simp [toC]
  have hkin_eq : ∀ ξ : Euc d, kin ξ * ‖𝓕 (toC u) ξ‖ ^ 2 = ∑ i : Fin d, ‖𝓕 (toC (pd i u)) ξ‖ ^ 2 := by
    intro ξ
    have hterm : ∀ i : Fin d, ‖𝓕 (toC (pd i u)) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖𝓕 (toC u) ξ‖ ^ 2 := fun i => by
      have hc : (2 * (Real.pi : ℂ) * ((ξ i : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [fourier_pd_core hu i ξ, hc, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    unfold kin
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hint_kin : Integrable (fun ξ => kin ξ * ‖𝓕 (toC u) ξ‖ ^ 2) := by
    simp_rw [hkin_eq]; exact integrable_finsetSum _ fun i _ => (hpl i).1
  refine ⟨hint_kin, ?_⟩
  simp_rw [hkin_eq]
  rw [integral_finsetSum _ fun i _ => (hpl i).1]
  unfold energy gradSq
  have hint_pd : ∀ i : Fin d, Integrable fun x => (pd i u x) ^ 2 := fun i => by
    have hsupp : HasCompactSupport (fun x => (pd i u x) ^ 2) :=
      (hpd_tf i).2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact ((hpd_tf i).1.continuous.pow 2).integrable_of_hasCompactSupport hsupp
  rw [integral_finsetSum _ fun i _ => hint_pd i]
  exact Finset.sum_congr rfl fun i _ => (hpl i).2.symm

private lemma sea_integrable_core {d : ℕ} (θ : ℝ) :
    Integrable (fun ξ : Euc d => max (θ - kin ξ) 0) := by
  have hc : Continuous (fun ξ : Euc d => max (θ - kin ξ) 0) := by
    unfold kin; fun_prop
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) (|θ| + 1)) fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  refine max_eq_right ?_
  unfold kin
  have hp : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ht : θ ≤ |θ| := le_abs_self θ
  have hx0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hx1 : 1 ≤ ‖ξ‖ := by linarith [abs_nonneg θ]
  have h1 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith
  have h2 : ‖ξ‖ ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by nlinarith
  nlinarith

private lemma trace_le_orthonormal {d n : ℕ} {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (G : Fin n → Euc d → ℝ) (hGmem : ∀ l, G l ∈ testFunctions U)
    (hGorth : ∀ i j, l2Inner (G i) (G j) = if i = j then 1 else 0) (θ : ℝ) :
    ∑ l : Fin n, (θ - energy (G l)) ≤ seaEnergy d θ * vol U := by
  -- Step 1: momentum bound `∑_l ‖𝓕 (toC (G l)) ξ‖² ≤ vol U` via Bessel's inequality in `L²(ℝ^d; ℂ)`.
  have hL : ∀ l : Fin n, MemLp (toC (G l)) 2 := fun l => toC_memLp (hGmem l)
  have horthC : Orthonormal ℂ (fun l : Fin n => (hL l).toLp (toC (G l))) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x => inner ℂ ((hL i).toLp (toC (G i)) x)
        ((hL j).toLp (toC (G j)) x)) =ᵐ[volume] fun x => ((G i x * G j x : ℝ) : ℂ) := by
      filter_upwards [(hL i).coeFn_toLp, (hL j).coeFn_toLp] with x hi hj
      rw [hi, hj, RCLike.inner_apply']; simp [toC]
    rw [integral_congr_ae hae, integral_complex_ofReal]
    change ((l2Inner (G i) (G j) : ℝ) : ℂ) = _
    rw [hGorth i j]; split_ifs <;> simp
  have hmom : ∀ ξ : Euc d, ∑ l : Fin n, ‖𝓕 (toC (G l)) ξ‖ ^ 2 ≤ vol U := by
    intro ξ
    let H : Euc d → ℂ := U.indicator fun x =>
      Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)
    have hH_norm : ∀ x : Euc d, ‖H x‖ = if x ∈ U then 1 else 0 := fun x => by
      dsimp only [H]
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, if_pos hx, Complex.norm_exp_ofReal_mul_I]
      · rw [Set.indicator_of_notMem hx, if_neg hx, norm_zero]
    have hH_meas : AEStronglyMeasurable H volume := by
      have hc : Continuous fun x : Euc d =>
          Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact (hc.measurable.indicator hU.1.measurableSet).aestronglyMeasurable
    have hH_memLp : MemLp H 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hH_meas]
      have hsq : (fun x : Euc d => ‖H x‖ ^ 2) = U.indicator (fun _ => (1 : ℝ)) := by
        ext x; rw [hH_norm x]; by_cases hx : x ∈ U <;> simp [hx]
      rw [hsq]
      exact (integrable_indicator_iff hU.1.measurableSet).mpr
        (integrableOn_const (hs := ne_of_lt hU.2.2))
    have hH_int : ∫ x : Euc d, ‖H x‖ ^ 2 = vol U := by
      have hsq : (fun x : Euc d => ‖H x‖ ^ 2) = U.indicator (fun _ => (1 : ℝ)) := by
        ext x; rw [hH_norm x]; by_cases hx : x ∈ U <;> simp [hx]
      rw [hsq, integral_indicator hU.1.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]; rfl
    have hkey : ∀ l : Fin n, ‖inner ℂ ((hL l).toLp (toC (G l))) (hH_memLp.toLp H)‖ =
        ‖𝓕 (toC (G l)) ξ‖ := by
      intro l
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun x => inner ℂ ((hL l).toLp (toC (G l)) x) (hH_memLp.toLp H x)) =ᵐ[volume]
          fun x => starRingEnd ℂ (Real.fourierChar (-inner ℝ x ξ) • toC (G l) x) := by
        filter_upwards [(hL l).coeFn_toLp, hH_memLp.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
        by_cases hx : x ∈ U
        · dsimp only [H]
          rw [Set.indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply]
          simp only [toC, smul_eq_mul, map_mul, Complex.conj_ofReal,
            Complex.star_def, ← Complex.exp_conj]
          rw [mul_comm]; congr 1; simp
        · have hg0 : G l x = 0 := by
            by_contra hne
            exact hx ((hGmem l).2.2 (subset_tsupport _ (Function.mem_support.mpr hne)))
          simp [toC, hg0]
      rw [integral_congr_ae hae, integral_conj, RCLike.norm_conj]
      rfl
    have hbessel := horthC.sum_inner_products_le (x := hH_memLp.toLp H) (s := Finset.univ)
    have hnorm_sq : ‖hH_memLp.toLp H‖ ^ 2 = vol U := by
      have h1 := L2.inner_def (𝕜 := ℂ) (hH_memLp.toLp H) (hH_memLp.toLp H)
      have hae : (fun x => inner ℂ (hH_memLp.toLp H x) (hH_memLp.toLp H x)) =ᵐ[volume]
          fun x => ((‖H x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hH_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply', Complex.conj_mul', Complex.ofReal_pow]
      rw [integral_congr_ae hae, integral_complex_ofReal] at h1
      rw [← hH_int]
      have h2 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hH_memLp.toLp H)).symm.trans h1
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h2)
    calc ∑ l : Fin n, ‖𝓕 (toC (G l)) ξ‖ ^ 2
        = ∑ l : Fin n, ‖inner ℂ ((hL l).toLp (toC (G l))) (hH_memLp.toLp H)‖ ^ 2 :=
          Finset.sum_congr rfl fun l _ => by rw [hkey l]
      _ ≤ ‖hH_memLp.toLp H‖ ^ 2 := hbessel
      _ = vol U := hnorm_sq
  -- Step 2: integrate `(θ - kin ξ) ∑_l ‖𝓕 (G l) ξ‖² ≤ max (θ - kin ξ) 0 * vol U`.
  have hmass1 : ∀ l : Fin n, mass (G l) = 1 := fun l => by
    have h := hGorth l l; rw [if_pos rfl] at h
    unfold mass; unfold l2Inner at h; simpa [sq] using h
  have hi : ∀ l : Fin n, Integrable fun ξ : Euc d => (θ - kin ξ) * ‖𝓕 (toC (G l)) ξ‖ ^ 2 := fun l => by
    have h := ((mass_eq_fourier (hGmem l)).1.const_mul θ).sub (energy_eq_fourier (hGmem l)).1
    exact h.congr (Eventually.of_forall fun ξ => by change θ * _ - _ = _; ring)
  have he : ∀ l : Fin n, θ - energy (G l) = ∫ ξ : Euc d, (θ - kin ξ) * ‖𝓕 (toC (G l)) ξ‖ ^ 2 := fun l => by
    have h1 := integral_sub ((mass_eq_fourier (hGmem l)).1.const_mul θ) (energy_eq_fourier (hGmem l)).1
    have h2 := integral_const_mul (μ := volume) θ (fun ξ : Euc d => ‖𝓕 (toC (G l)) ξ‖ ^ 2)
    calc θ - energy (G l)
        = θ * mass (G l) - energy (G l) := by rw [hmass1 l, mul_one]
      _ = θ * (∫ ξ, ‖𝓕 (toC (G l)) ξ‖ ^ 2) - ∫ ξ, kin ξ * ‖𝓕 (toC (G l)) ξ‖ ^ 2 := by
          rw [(mass_eq_fourier (hGmem l)).2, (energy_eq_fourier (hGmem l)).2]
      _ = ∫ ξ, (θ * ‖𝓕 (toC (G l)) ξ‖ ^ 2 - kin ξ * ‖𝓕 (toC (G l)) ξ‖ ^ 2) := by
          rw [← h2, ← h1]
      _ = ∫ ξ, (θ - kin ξ) * ‖𝓕 (toC (G l)) ξ‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun ξ => by ring)
  calc ∑ l : Fin n, (θ - energy (G l))
      = ∑ l : Fin n, ∫ ξ : Euc d, (θ - kin ξ) * ‖𝓕 (toC (G l)) ξ‖ ^ 2 :=
        Finset.sum_congr rfl fun l _ => he l
    _ = ∫ ξ : Euc d, ∑ l : Fin n, (θ - kin ξ) * ‖𝓕 (toC (G l)) ξ‖ ^ 2 :=
        (integral_finsetSum _ fun l _ => hi l).symm
    _ ≤ ∫ ξ : Euc d, max (θ - kin ξ) 0 * vol U := by
        refine integral_mono (integrable_finsetSum _ fun l _ => hi l)
          ((sea_integrable_core θ).mul_const _) fun ξ => ?_
        rw [← Finset.mul_sum]
        calc (θ - kin ξ) * ∑ l : Fin n, ‖𝓕 (toC (G l)) ξ‖ ^ 2
            ≤ max (θ - kin ξ) 0 * ∑ l : Fin n, ‖𝓕 (toC (G l)) ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ ≤ max (θ - kin ξ) 0 * vol U :=
              mul_le_mul_of_nonneg_left (hmom ξ) (le_max_right _ _)
    _ = seaEnergy d θ * vol U := integral_mul_const _ _

/-- In dimension d ≥ 1, for an open set U of positive finite volume,
`dirichletEig0 U k → ∞` as `k → ∞`. -/
theorem dirichletEig0_tendsto_atTop
    {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    Tendsto (dirichletEig0 U) atTop atTop := by
  have hUne : U.Nonempty := by
    by_contra hemp
    have h0 := hU.2.1; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at h0
    exact lt_irrefl _ h0
  rw [tendsto_atTop_atTop]
  intro M
  let N : ℕ := Nat.ceil (seaEnergy d (M + 1) * vol U) + 1
  refine ⟨N, fun k hk => ?_⟩
  unfold dirichletEig0
  refine le_csInf (eigSet_nonempty hd hU.1 hUne k) ?_
  rintro m ⟨V, hVle, hVdim, hVbd⟩
  by_contra hlt
  push Not at hlt
  -- Embed `V` linearly and injectively into `Lp ℝ 2 volume` to extract an `L²`-orthonormal basis.
  have hmemLp : ∀ u : V, MemLp u.1 2 (volume : Measure (Euc d)) := fun u =>
    (hVle u.2).1.continuous.memLp_of_hasCompactSupport (hVle u.2).2.1
  let T : V →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Euc d)) :=
    { toFun := fun u => (hmemLp u).toLp u.1
      map_add' := fun u v => by
        rw [← MemLp.toLp_add (hmemLp u) (hmemLp v)]; rfl
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c (hmemLp u)]; rfl }
  have hTinj : Function.Injective T := by
    intro u v huv
    have hae : u.1 =ᵐ[volume] v.1 :=
      (hmemLp u).coeFn_toLp.symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume : Measure (Euc d)) => (f : Euc d → ℝ)) huv)).trans
          (hmemLp v).coeFn_toLp)
    apply Subtype.ext; ext x; by_contra hne
    have hdiff_cont : Continuous fun y : Euc d => (u.1 y - v.1 y) ^ 2 :=
      ((hVle u.2).1.continuous.sub (hVle v.2).1.continuous).pow 2
    have hdiff_supp : HasCompactSupport fun y : Euc d => (u.1 y - v.1 y) ^ 2 :=
      ((hVle u.2).2.1.sub (hVle v.2).2.1).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hpos : 0 < ∫ y : Euc d, (u.1 y - v.1 y) ^ 2 :=
      hdiff_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hdiff_supp
        (fun _ => sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    have hzero : ∫ y : Euc d, (u.1 y - v.1 y) ^ 2 = 0 := by
      have hae0 : (fun y : Euc d => (u.1 y - v.1 y) ^ 2) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae] with y hy; rw [hy, sub_self, zero_pow two_ne_zero]
      rw [integral_congr_ae hae0, integral_zero]
    linarith
  let W : Submodule ℝ (Lp ℝ 2 (volume : Measure (Euc d))) := LinearMap.range T
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  have hWdim : Module.finrank ℝ W = k + 1 := by
    rw [LinearMap.finrank_range_of_inj hTinj, hVdim]
  haveI : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  let e : OrthonormalBasis (Fin (k + 1)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivOfCardEq (by simp [hWdim]))
  let G : Fin (k + 1) → V := fun i => Classical.choose (e i).2
  have hGT : ∀ i : Fin (k + 1), T (G i) = (e i).1 := fun i => Classical.choose_spec (e i).2
  have hGorth : ∀ i j : Fin (k + 1), l2Inner (G i).1 (G j).1 = if i = j then 1 else 0 := by
    intro i j
    have hin : inner ℝ (e i).1 (e j).1 = if i = j then 1 else 0 := by
      have h := orthonormal_iff_ite.mp e.orthonormal i j
      simpa [Submodule.coe_inner] using h
    rw [← hGT i, ← hGT j, MeasureTheory.L2.inner_def] at hin
    have hae : (fun x => inner ℝ (T (G i) x) (T (G j) x)) =ᵐ[volume]
        fun x => (G i).1 x * (G j).1 x := by
      filter_upwards [(hmemLp (G i)).coeFn_toLp, (hmemLp (G j)).coeFn_toLp] with x hi hj
      change inner ℝ ((hmemLp (G i)).toLp (G i).1 x) ((hmemLp (G j)).toLp (G j).1 x) = _
      rw [hi, hj, RCLike.inner_apply']; rfl
    rw [integral_congr_ae hae] at hin
    exact hin
  have htrace := trace_le_orthonormal hU (fun i => (G i).1) (fun i => hVle (G i).2) hGorth (M + 1)
  have hlow : ((k + 1 : ℕ) : ℝ) ≤ ∑ l : Fin (k + 1), ((M + 1) - energy (G l).1) := by
    have h1 : ∀ l : Fin (k + 1), (1 : ℝ) ≤ (M + 1) - energy (G l).1 := fun l => by
      have hmass1 : mass (G l).1 = 1 := by
        have h := hGorth l l; rw [if_pos rfl] at h
        unfold mass; unfold l2Inner at h; simpa [sq] using h
      have hle := hVbd (G l).1 (G l).2
      rw [hmass1, mul_one] at hle
      linarith
    calc ((k + 1 : ℕ) : ℝ) = ∑ _l : Fin (k + 1), (1 : ℝ) := by simp
      _ ≤ ∑ l : Fin (k + 1), ((M + 1) - energy (G l).1) := Finset.sum_le_sum fun l _ => h1 l
  have hge : seaEnergy d (M + 1) * vol U + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
    have hN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hceil : seaEnergy d (M + 1) * vol U ≤ (Nat.ceil (seaEnergy d (M + 1) * vol U) : ℝ) :=
      Nat.le_ceil _
    have hN' : (N : ℝ) = (Nat.ceil (seaEnergy d (M + 1) * vol U) : ℝ) + 1 := by
      dsimp only [N]; push_cast; rfl
    push_cast; linarith
  linarith

/-- For d ≥ 1, open U of positive finite volume and n ≥ 1, `N_U(E) < n ↔ E < λ_n(U)`. -/
theorem dirichletCount_lt_iff_lt_eig
    {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {E : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    dirichletCount U E < n ↔ E < dirichletEig U n := by
  have hUne : U.Nonempty := by
    by_contra hemp
    have h0 := hU.2.1; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at h0
    exact lt_irrefl _ h0
  have hUne' : U ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hUne
  have hmono : Monotone (dirichletEig0 U) := dirichletEig0_mono hd hU.1 hUne
  have htend : Tendsto (dirichletEig0 U) atTop atTop := dirichletEig0_tendsto_atTop hd hU
  rcases (tendsto_atTop.mp htend (E + 1)).exists_forall_of_atTop with ⟨M, hM⟩
  have hfin : {k : ℕ | dirichletEig0 U k ≤ E}.Finite :=
    (Set.finite_lt_nat M).subset fun k hk => by
      change k < M
      by_contra hge
      have hle : M ≤ k := not_lt.mp hge
      have hkE : dirichletEig0 U k ≤ E := hk
      linarith [hM k hle]
  have hncard_Iio : ∀ m : ℕ, (Set.Iio m).ncard = m := fun m => by
    have heq : Set.Iio m = (Finset.range m : Set ℕ) := by ext k; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  unfold dirichletCount dirichletEig
  rw [if_neg hUne']
  constructor
  · intro hlt
    by_contra hle; push Not at hle
    have hsub : Set.Iio n ⊆ {k : ℕ | dirichletEig0 U k ≤ E} := fun k hk => by
      have hk' : k < n := hk
      exact le_trans (hmono (by omega : k ≤ n - 1)) hle
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [hncard_Iio n] at hcard
    omega
  · intro hgt
    have hsub : {k : ℕ | dirichletEig0 U k ≤ E} ⊆ Set.Iio (n - 1) := fun k hk => by
      change k < n - 1
      by_contra hge
      have hle : n - 1 ≤ k := not_lt.mp hge
      have hkE : dirichletEig0 U k ≤ E := hk
      have := hmono hle; linarith
    have hcard := Set.ncard_le_ncard hsub (Set.finite_lt_nat (n - 1))
    rw [hncard_Iio (n - 1)] at hcard
    omega

/-- Closed count equivalence: `n ≤ N_U(E) ↔ λ_n(U) ≤ E` (`n ≥ 1`). -/
theorem le_dirichletCount_iff_eig_le
    {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {E : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    n ≤ dirichletCount U E ↔ dirichletEig U n ≤ E := by
  rw [← not_lt, dirichletCount_lt_iff_lt_eig hd hU hn, not_lt]

/-- Counting function scaling under dilation: `N_{r U}(E) = N_U(r² E)` for `r > 0`. -/
theorem dirichletCount_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) (E : ℝ) :
    dirichletCount (dilateSet r U) E = dirichletCount U (r ^ 2 * E) := by
  unfold dirichletCount
  have hemp : dilateSet r U = ∅ ↔ U = ∅ := by
    constructor
    · intro h; ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : r • x ∈ dilateSet r U := by
        show r⁻¹ • (r • x) ∈ U; rwa [inv_smul_smul₀ (ne_of_gt hr)]
      rw [h] at hmem; exact hmem
    · intro h; ext x; simp [dilateSet, h]
  by_cases hU : U = ∅
  · rw [if_pos (hemp.mpr hU), if_pos hU]
  · rw [if_neg (mt hemp.mp hU), if_neg hU]
    congr 1; ext k
    simp only [Set.mem_setOf_eq, dirichletEig0_dilateSet hr U k, zpow_neg, zpow_two, ← sq,
      inv_mul_le_iff₀ (sq_pos_of_pos hr), mul_comm E (r ^ 2)]

/-- A smooth test scaled by a scalar has its energy scaled by the square. -/
theorem energy_mul {d : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}
    (hv : v ∈ testFunctions U) (c : ℝ) : energy (c • v) = c ^ 2 * energy v := by
  have hv' : Differentiable ℝ v := hv.1.differentiable (by simp)
  unfold energy
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold gradSq
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pd
  rw [show c • v = fun y => c * v y from rfl, fderiv_const_mul (hv' x)]
  simp [mul_pow]

private theorem sea_small {d : ℕ} (hd : 1 ≤ d) (V : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ seaEnergy d θ * V < θ := by
  let B := Metric.ball (0 : Euc d) 1
  have ht : Tendsto (fun r : ℝ => r ^ d * vol B * V) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (hid.pow d).mul_const (vol B)
    simpa [zero_pow (show d ≠ 0 by omega)] using h.mul_const V
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrV⟩ := (hpos.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  change 0 < r at hr
  have hball : Metric.ball (0 : Euc d) r = dilateSet r B := by
    ext x
    simp [B, dilateSet, Metric.mem_ball, norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr]
  have hbound : seaEnergy d (r^2) ≤ vol (Metric.ball (0 : Euc d) r) * r^2 := by
    have hfin : volume (Metric.ball (0 : Euc d) r) < ⊤ := Metric.isBounded_ball.measure_lt_top
    have heq : seaEnergy d (r^2) =
        ∫ x in Metric.ball (0 : Euc d) r, max (r^2 - kin x) 0 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
      apply max_eq_right
      have : r ≤ 2 * Real.pi * ‖x‖ := hx.trans
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi]))
      exact sub_nonpos.mpr (pow_le_pow_left₀ hr.le this 2)
    rw [heq]
    calc
      _ ≤ ∫ _ in Metric.ball (0 : Euc d) r, r ^ 2 := by
        refine integral_mono (sea_integrable_core _).integrableOn
          (integrableOn_const hfin.ne) (fun x => ?_)
        exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by simp [vol, Measure.real]
  refine ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩
  by_cases hV : 0 ≤ V
  · rw [hball, vol_dilateSet hr] at hbound
    exact (mul_le_mul_of_nonneg_right hbound hV).trans_lt
      (by nlinarith [mul_lt_mul_of_pos_right hrV (sq_pos_of_pos hr)])
  · have hnn : 0 ≤ seaEnergy d (r ^ 2) := integral_nonneg fun _ => le_max_right _ _
    exact (mul_nonpos_of_nonneg_of_nonpos hnn (lt_of_not_ge hV).le).trans_lt (sq_pos_of_pos hr)

/-- A Poincaré constant exists for any positive finite-volume open set, even unbounded.
Apply the one-vector Fourier trace inequality at a small positive energy. -/
theorem core_poincare {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ testFunctions U, c * mass v ≤ energy v := by
  obtain ⟨θ, _, hθ⟩ := sea_small hd (vol U)
  refine ⟨θ - seaEnergy d θ * vol U, sub_pos.mpr hθ, ?_⟩
  intro v hv
  by_cases hm : 0 < mass v
  · let c := (Real.sqrt (mass v))⁻¹
    have hc : c ^ 2 = (mass v)⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hm.le]
    have ho : l2Inner (c • v) (c • v) = 1 := by
      have he : l2Inner (c • v) (c • v) = c ^ 2 * mass v := by
        unfold l2Inner mass
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [he, hc, inv_mul_cancel₀ hm.ne']
    have ht := trace_le_orthonormal (n := 1) hU (fun _ => c • v)
      (fun _ => (testFunctions U).smul_mem c hv)
      (fun i j => by rw [if_pos (Subsingleton.elim i j)]; exact ho) θ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      energy_mul hv, hc, ← div_eq_inv_mul] at ht
    exact (le_div_iff₀ hm).mp (by linarith)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ.le) (not_lt.mp hm)).trans
      (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Drum
end
