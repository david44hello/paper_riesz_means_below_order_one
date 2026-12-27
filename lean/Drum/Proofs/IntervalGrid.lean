-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Interval

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Drum
open Classical

/-!
## Closed counting on the line by translated grids

Fix frequencies `√E < q < p`. The variational definition gives a trial
space of dimension `N_U(E)` on which every nonzero vector has Rayleigh
quotient below `q²`. A grid of spacing `π / p` detects every such vector
by the cell inequality. Finite generation lets us use the same finite
grid window for the whole space and for every shift. Averaging over one
spacing gives `(π / p) N_U(E) ≤ |U|`, then we let `p` decrease to `√E`.
-/

namespace IntervalGrid

/-- Orient the real line along the unique coordinate. -/
def axis : ℝ ≃ₗᵢ[ℝ] Euc 1 where
  toFun x := EuclideanSpace.single 0 x
  invFun y := y 0
  left_inv x := by simp
  right_inv y := by
    ext i
    fin_cases i
    simp
  map_add' x y := by
    ext i
    fin_cases i
    simp
  map_smul' c x := by
    ext i
    fin_cases i
    simp
  norm_map' x := by simp

theorem integral_axis (f : Euc 1 → ℝ) :
    (∫ t : ℝ, f (axis t)) = ∫ x, f x :=
  axis.measurePreserving.integral_comp axis.toHomeomorph.measurableEmbedding f

theorem deriv_axis {U : Set (Euc 1)} {v : Euc 1 → ℝ} (hv : v ∈ testFunctions U) (t : ℝ) :
    HasDerivAt (fun s => v (axis s)) (pd 0 v (axis t)) t := by
  exact ((hv.1.differentiable (by simp) (axis t)).hasFDerivAt.comp_hasDerivAt t
    (axis.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt))

theorem mass_pos {U : Set (Euc 1)} {v : Euc 1 → ℝ} (hv : v ∈ testFunctions U)
    (hne : v ≠ 0) : 0 < mass v := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hs : HasCompactSupport (fun t => (v t) ^ 2) :=
    hv.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact (hv.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hs (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

variable {U : Set (Euc 1)} {V : Submodule ℝ (Euc 1 → ℝ)}

/-- Finite generation gives a single bounded window, also for unbounded domains. -/
theorem common_window (hV : V ≤ testFunctions U) (hdim : 0 < Module.finrank ℝ V) :
    ∃ R : ℝ, ∀ v ∈ V, ∀ t : ℝ, v (axis t) ≠ 0 → |t| < R := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp
    (Module.Finite.iff_fg.mp (Module.finite_of_finrank_pos hdim))
  have hmem (v) (hv : v ∈ s) : v ∈ testFunctions U :=
    hV (hspan ▸ (Submodule.subset_span hv : v ∈ Submodule.span ℝ s))
  let K := ⋃ v ∈ s, tsupport v
  have hK : IsCompact K := hs.isCompact_biUnion (fun v hv => (hmem v hv).2.1)
  have hVK : V ≤ testFunctions K := by
    rw [← hspan]
    refine Submodule.span_le.mpr fun v hv => ⟨(hmem v hv).1, (hmem v hv).2.1, ?_⟩
    exact subset_iUnion₂_of_subset v hv (by rfl)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Euc 1)
  refine ⟨R, fun v hv t ht => ?_⟩
  have h := hR ((hVK hv).2.2 (subset_tsupport v (Function.mem_support.mpr ht)))
  simpa only [Metric.mem_ball, dist_zero_right, axis.norm_map, Real.norm_eq_abs] using h

/-- Left endpoint of the cell with index `i`. -/
def node (a h : ℝ) (i : ℕ) : ℝ := a + i * h

@[simp] theorem node_zero (a h : ℝ) : node a h 0 = a := by simp [node]

theorem node_succ (a h : ℝ) (i : ℕ) :
    node a h (i+1) = node a h i + h := by
  simp [node, add_mul, add_assoc]

theorem node_le (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) : a ≤ node a h n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)

/-- On a subcritical interval, the negative logarithmic derivative of the
positive cosine centered at its midpoint solves the Riccati equation. -/
theorem riccati {a b q : ℝ} (hq : 0 < q) (hs : q * (b-a) < Real.pi) :
    ∃ g : ℝ → ℝ, ∀ x ∈ Icc a b, HasDerivAt g (q^2 + (g x)^2) x := by
  let u (x : ℝ) := q * (x - (a+b)/2)
  refine ⟨fun x => q * Real.tan (u x), fun x hx => ?_⟩
  have hc : Real.cos (u x) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    unfold u
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 hq.le]
    · linarith [mul_le_mul_of_nonneg_left hx.2 hq.le]
  have hu : HasDerivAt u q x := by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).sub_const ((a+b)/2)).const_mul q)
  have ht : 1 / Real.cos (u x) ^ 2 = 1 + Real.tan (u x) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (u x)]
  have hd := (((Real.hasDerivAt_tan hc).comp x hu).const_mul q)
  rw [ht] at hd
  convert hd using 1
  · rfl
  · ring

/-- Completion of the square on one grid cell. Strict slack in the
frequency keeps the boundary term regular all the way to both ends. -/
theorem cell {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q) (hs : q * (b-a) < Real.pi)
    {f d : ℝ → ℝ} (hf : Continuous f) (hd : Continuous d)
    (hfd : ∀ x, HasDerivAt f (d x) x) (ha : f a = 0) (hb : f b = 0) :
    q^2 * (∫ t in a..b, f t ^ 2) ≤ ∫ t in a..b, d t ^ 2 := by
  obtain ⟨g, hg⟩ := riccati hq hs
  let F (x : ℝ) := g x * (f x)^2
  let D (x : ℝ) := (q^2 + (g x)^2) * (f x)^2 + g x * (2 * f x * d x)
  have hgc : ContinuousOn g (Icc a b) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hD : IntervalIntegrable D volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    unfold D
    fun_prop
  have hF (x) (hx : x ∈ uIcc a b) : HasDerivAt F (D x) x := by
    rw [uIcc_of_le hab] at hx
    have h := (hg x hx).mul ((hfd x).pow 2)
    simp at h
    exact h
  have hz : (∫ x in a..b, D x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hD]
    simp [F, ha, hb]
  have hi : IntervalIntegrable (fun x => d x ^ 2) volume a b :=
    (hd.pow 2).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => q^2 * f x ^ 2) volume a b :=
    ((hf.pow 2).intervalIntegrable _ _).const_mul _
  -- The difference d² + D - q² f² is exactly (d + g f)².
  have h := intervalIntegral.integral_mono_on hab hj (hi.add hD) (fun x _ => by
    unfold D
    nlinarith only [sq_nonneg (d x + g x * f x)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hD, hz, add_zero] at h
  exact h

/-- Add the cell inequalities, counting both ends of the finite grid. -/
theorem grid {a h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hs : q * h < Real.pi)
    {f d : ℝ → ℝ} (hf : Continuous f) (hd : Continuous d)
    (hfd : ∀ x, HasDerivAt f (d x) x)
    {n : ℕ} (hz : ∀ i ≤ n, f (node a h i) = 0) :
    q^2 * (∫ t in a..node a h n, f t ^ 2) ≤ ∫ t in a..node a h n, d t ^ 2 := by
  have sum_sq (g : ℝ → ℝ) (hg : Continuous g) :
      (∑ i ∈ Finset.range n, ∫ t in node a h i..node a h (i+1), g t ^ 2) =
        ∫ t in a..node a h n, g t ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (f := fun t => g t ^ 2)
      (fun _ _ => (hg.pow 2).intervalIntegrable _ _), node_zero]
  rw [← sum_sq f hf, ← sum_sq d hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hlt := Finset.mem_range.mp hi
  exact cell (by rw [node_succ]; exact le_add_of_nonneg_right hh.le) hq
    (by rw [node_succ, add_sub_cancel_left]; exact hs) hf hd hfd
    (hz i hlt.le) (hz (i+1) hlt)

/-- Vanishing on the nodes forces a lower bound on the entire Dirichlet
energy. Only the mass has to be supported inside the window. -/
theorem invisible {v : Euc 1 → ℝ} (hv : v ∈ testFunctions U)
    {a h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hs : q * h < Real.pi)
    {n : ℕ} (hsup : ∀ t, v (axis t) ≠ 0 → t ∈ Ioc a (node a h n))
    (hz : ∀ i ≤ n, v (axis (node a h i)) = 0) :
    q^2 * mass v ≤ energy v := by
  let f (t : ℝ) := v (axis t)
  let d (t : ℝ) := pd 0 v (axis t)
  have hf : Continuous f := hv.1.continuous.comp axis.continuous
  have hc : Continuous (pd 0 v) :=
    (hv.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Continuous d := hc.comp axis.continuous
  have hdc : HasCompactSupport (pd 0 v) :=
    hv.2.1.fderiv_apply ℝ (EuclideanSpace.single 0 1)
  have hd2 : HasCompactSupport (fun t => d t ^ 2) :=
    (hdc.comp_homeomorph axis.toHomeomorph).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hid : Integrable (fun t => d t ^ 2) :=
    (hd.pow 2).integrable_of_hasCompactSupport hd2
  have hmass : (∫ t in a..node a h n, f t ^ 2) = mass v := by
    rw [intervalIntegral.integral_of_le (node_le a hh n),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_axis (fun x => v x ^ 2)
    · intro x hx
      have h : f x = 0 := by
        by_contra he
        exact hx (hsup x he)
      rw [h, zero_pow two_ne_zero]
  calc
    _ = q^2 * (∫ t in a..node a h n, f t ^ 2) := by rw [hmass]
    _ ≤ ∫ t in a..node a h n, d t ^ 2 := grid hh hq hs hf hd (deriv_axis hv) hz
    _ ≤ ∫ t, d t ^ 2 := by
      rw [intervalIntegral.integral_of_le (node_le a hh n)]
      exact setIntegral_le_integral hid (ae_of_all _ fun _ => sq_nonneg _)
    _ = ∫ x, (pd 0 v x) ^ 2 := integral_axis (fun x => (pd 0 v x) ^ 2)
    _ = energy v := by simp [energy, gradSq]

/-- A translate sweeps exactly one cell per node as the shift runs from
zero to the spacing. Integrating a uniform lower bound on the samples
therefore bounds it by the whole integral divided by the spacing. -/
theorem average {h : ℝ} (hh : 0 < h) (a : ℝ) (n : ℕ)
    {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    {C : ℝ} (hl : ∀ s ∈ Icc 0 h, C ≤ ∑ i ∈ Finset.range n, w (node (s + a) h i)) :
    h * C ≤ ∫ x, w x := by
  let f (i : ℕ) (s : ℝ) := w (s + node a h i)
  have hi (i) (_ : i ∈ Finset.range n) : IntervalIntegrable (f i) volume 0 h :=
    (hw.comp_add_right (node a h i)).intervalIntegrable
  have hle (s) (hs : s ∈ Icc 0 h) : C ≤ ∑ i ∈ Finset.range n, f i s := by
    simpa only [f, node, add_assoc] using hl s hs
  calc
    h * C = ∫ _ in (0:ℝ)..h, C := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ ∫ s in (0:ℝ)..h, ∑ i ∈ Finset.range n, f i s :=
      intervalIntegral.integral_mono_on hh.le intervalIntegrable_const
        ((IntervalIntegrable.sum _ hi).congr (by intro x _; rw [Finset.sum_apply])) hle
    _ = ∑ i ∈ Finset.range n, ∫ t in node a h i..node a h (i+1), w t := by
      rw [intervalIntegral.integral_finsetSum hi]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f
      rw [intervalIntegral.integral_comp_add_right, zero_add, node_succ, add_comm h]
    _ = ∫ t in a..node a h n, w t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _ => hw.intervalIntegrable), node_zero]
    _ ≤ ∫ x, w x := by
      rw [intervalIntegral.integral_of_le (node_le _ hh _)]
      exact setIntegral_le_integral hw (ae_of_all _ hw0)

/-- Evaluate only at nodes lying in the open set. The other node
values vanish automatically, so the evaluation map has trivial kernel. -/
theorem rank_le_samples (hV : V ≤ testFunctions U)
    {a h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hs : q * h < Real.pi)
    (hstrict : ∀ v ∈ V, v ≠ 0 → energy v < q^2 * mass v)
    {n : ℕ} (hsup : ∀ v ∈ V, ∀ t, v (axis t) ≠ 0 → t ∈ Ioc a (node a h n)) :
    (Module.finrank ℝ V : ℝ) ≤
      ∑ i ∈ Finset.range (n+1), U.indicator (fun _ => (1 : ℝ)) (axis (node a h i)) := by
  let S := (Finset.range (n+1)).filter fun i => axis (node a h i) ∈ U
  let L : V →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun v i => v.val (axis (node a h i.val))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    change v.val = 0
    by_contra hne
    apply (hstrict v.val v.property hne).not_ge
    apply invisible (hV v.property) hh hq hs (hsup _ v.property)
    intro i hi
    by_cases hu : axis (node a h i) ∈ U
    · exact congrFun hv ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩⟩
    · by_contra h
      exact hu ((hV v.property).2.2 (subset_tsupport v.val (Function.mem_support.mpr h)))
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_coe] at hr
  simpa only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, S]
    using (Nat.cast_le (α := ℝ)).mpr hr

/-- Average the dimension bound over shifts of a grid that covers all
trial supports, even at its extreme shifts. -/
theorem trial_bound (hU : IsFiniteVolOpen U) (hV : V ≤ testFunctions U)
    (hdim : 0 < Module.finrank ℝ V)
    {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (hs : q * h < Real.pi)
    (hstrict : ∀ v ∈ V, v ≠ 0 → energy v < q^2 * mass v) :
    h * (Module.finrank ℝ V : ℝ) ≤ vol U := by
  obtain ⟨R, hR⟩ := common_window hV hdim
  let a := -R - h
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - a) / h)
  have hn' := (div_lt_iff₀ hh).mp hn
  let w := U.indicator (fun _ => (1 : ℝ))
  have hw : Integrable w :=
    (integrable_indicator_iff hU.1.measurableSet).mpr (integrableOn_const hU.2.2.ne)
  have hi : Integrable (fun t => w (axis t)) :=
    (axis.measurePreserving.integrable_comp hw.aestronglyMeasurable).mpr hw
  have hw0 (t : ℝ) : 0 ≤ w (axis t) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hvol : (∫ t, w (axis t)) = vol U := by
    rw [integral_axis]
    unfold w
    rw [integral_indicator hU.1.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [← hvol]
  apply average hh a (n+1) hi hw0
  intro s hsh
  refine rank_le_samples hV hh hq hs hstrict ?_
  intro v hv t ht
  obtain ⟨hl, hr⟩ := abs_lt.mp (hR v hv t ht)
  constructor
  · dsimp [a]
    linarith [hsh.2]
  · unfold node
    linarith [hsh.1]

/-- Use two frequencies above the threshold. The lower one gives the
strict Rayleigh bound, and the higher one determines the grid spacing. -/
theorem count_le_above (hU : IsFiniteVolOpen U) {E p : ℝ} (hE : 0 < E)
    (hp : Real.sqrt E < p) :
    (dirichletCount U E : ℝ) ≤ 1 / Real.pi * vol U * p := by
  have hp0 := (Real.sqrt_pos.mpr hE).trans hp
  have hpi := Real.pi_pos
  cases hcnt : dirichletCount U E with
  | zero =>
    have hvol := hU.vol_pos
    simp only [Nat.cast_zero]
    positivity
  | succ k =>
    have hk : dirichletEig0 U k ≤ E := by
      have he := (le_dirichletCount_iff_eig_le (d := 1) le_rfl hU (E := E)
        (Nat.succ_pos k)).mp hcnt.ge
      simpa [dirichletEig] using he
    obtain ⟨q, heq, hqp⟩ := exists_between hp
    have hq := (Real.sqrt_pos.mpr hE).trans heq
    have he : dirichletEig0 U k < q^2 := by
      refine hk.trans_lt ?_
      calc
        E = (Real.sqrt E)^2 := (Real.sq_sqrt hE.le).symm
        _ < q^2 := by nlinarith [Real.sqrt_nonneg E]
    have hne : U.Nonempty := nonempty_of_measure_ne_zero hU.2.1.ne'
    obtain ⟨m, ⟨V, hV, hdim, hb⟩, hm⟩ :=
      exists_lt_of_csInf_lt (eigSet_nonempty le_rfl hU.1 hne k) he
    have hs : q * (Real.pi / p) < Real.pi := by
      rw [← mul_div_assoc, div_lt_iff₀ hp0, mul_comm q]
      exact mul_lt_mul_of_pos_left hqp hpi
    have ht := trial_bound hU hV (by omega) (div_pos hpi hp0) hq hs
      (fun v hv hn => (hb v hv).trans_lt (mul_lt_mul_of_pos_right hm (mass_pos (hV hv) hn)))
    rw [hdim, div_mul_eq_mul_div, div_le_iff₀ hp0, mul_comm Real.pi] at ht
    rw [one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hpi]
    exact ht

/-- Approach the closed threshold from above, retaining eigenvalues
at the endpoint with their full multiplicity. -/
theorem count_le (hU : IsFiniteVolOpen U) {E : ℝ} (hE : 0 < E) :
    (dirichletCount U E : ℝ) ≤ 1 / Real.pi * vol U * Real.sqrt E := by
  have hc : ContinuousAt (fun t : ℝ => 1 / Real.pi * vol U * t) (Real.sqrt E) :=
    continuousAt_const.mul continuousAt_id
  refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi (Real.sqrt E))) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact count_le_above hU hE hp

end IntervalGrid

/-- The one-dimensional closed count gap of Section 6, proved by
sampling trial functions on translated grids. -/
theorem intervalGrid_proof : IntervalCount := by
  intro U hU E hE
  unfold countGap
  rw [sub_nonneg, weylConst_zero_one, Nat.cast_one, ← Real.sqrt_eq_rpow]
  exact IntervalGrid.count_le hU hE

end Drum
end
