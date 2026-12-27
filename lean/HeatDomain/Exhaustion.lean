-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pass the smooth min-max to open exhaustions using finite bases of tests.
module
public import HeatDomain.TestSpace

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}
open Set
variable {k : ℕ} {W : Set (Space d)}

theorem testFunctions_mono (hUW : U ⊆ W) :
    testFunctions U ≤ testFunctions W := by
  rintro u ⟨hs, hc, ht⟩
  exact ⟨hs, hc, ht.trans hUW⟩

theorem dirichletUpperBounds_mono (hUW : U ⊆ W) (k : ℕ) :
    dirichletUpperBounds U k ⊆ dirichletUpperBounds W k := by
  rintro m ⟨V, hV, hdim, hE⟩
  exact ⟨V, hV.trans (testFunctions_mono hUW), hdim, hE⟩

theorem eigenvalue_le_of_mem {m : ℝ}
    (hm : m ∈ dirichletUpperBounds U k)
    (h₀ : ∀ a ∈ dirichletUpperBounds U k, 0 ≤ a) :
    eigenvalue U k ≤ m := by
  unfold eigenvalue
  exact csInf_le ⟨0, fun a ha => h₀ a ha⟩ hm

/-- Enlarging the domain decreases the variational eigenvalue,
provided the smaller admissible set is nonempty and the larger
admissible set is bounded below by zero. -/
theorem eigenvalue_anti_domain (hUW : U ⊆ W)
    (hne : (dirichletUpperBounds U k).Nonempty)
    (h₀ : ∀ m ∈ dirichletUpperBounds W k, 0 ≤ m) :
    eigenvalue W k ≤ eigenvalue U k := by
  unfold eigenvalue
  exact le_csInf hne fun _ hm =>
    eigenvalue_le_of_mem
      (dirichletUpperBounds_mono hUW k hm) h₀

/-! ### Compact supports and finite-dimensional test spaces -/

/-- A fixed test function belongs to every sufficiently large
ball truncation of its domain. -/
theorem eventually_mem_testFunctions_inter_ball
    {u : Space d → ℝ} (hu : u ∈ testFunctions U) :
    ∀ᶠ n : ℕ in atTop,
      u ∈ testFunctions (U ∩ Metric.ball 0 (n : ℝ)) := by
  rcases hu with ⟨hs, hc, ht⟩
  obtain ⟨R, hR⟩ :=
    hc.isCompact.isBounded.subset_ball (0 : Space d)
  filter_upwards
    [tendsto_natCast_atTop_atTop.eventually_gt_atTop R]
    with n hn
  exact ⟨hs, hc, fun x hx =>
    ⟨ht hx, Metric.ball_subset_ball hn.le (hR hx)⟩⟩

/-- A finite-dimensional space of test functions belongs entirely
to every sufficiently large ball truncation.

Apply the preceding lemma simultaneously to a finite basis.
The truncated test functions form a submodule, so they contain
the span of that basis. -/
theorem eventually_le_testFunctions_inter_ball
    {V : Submodule ℝ (Space d → ℝ)}
    [FiniteDimensional ℝ V]
    (hV : V ≤ testFunctions U) :
    ∀ᶠ n : ℕ in atTop,
      V ≤ testFunctions (U ∩ Metric.ball 0 (n : ℝ)) := by
  let b := Module.finBasis ℝ V
  have hb :
      ∀ i : Fin (Module.finrank ℝ V),
        ∀ᶠ n : ℕ in atTop,
          (b i : Space d → ℝ) ∈
            testFunctions (U ∩ Metric.ball 0 (n : ℝ)) :=
    fun i =>
      eventually_mem_testFunctions_inter_ball
        (hV (b i).property)
  filter_upwards [Filter.eventually_all.mpr hb] with n hn
  let T := testFunctions (U ∩ Metric.ball 0 (n : ℝ))
  have htop : (⊤ : Submodule ℝ V) ≤ T.comap V.subtype := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hn i
  intro u hu
  exact htop
    (show (⟨u, hu⟩ : V) ∈ (⊤ : Submodule ℝ V) by simp)

/-- Every admissible bound on `U` is admissible on all
sufficiently large ball truncations, with the same witness `V`. -/
theorem eventually_mem_dirichletUpperBounds_inter_ball
    {m : ℝ} (hm : m ∈ dirichletUpperBounds U k) :
    ∀ᶠ n : ℕ in atTop,
      m ∈ dirichletUpperBounds
        (U ∩ Metric.ball 0 (n : ℝ)) k := by
  rcases hm with ⟨V, hV, hdim, hE⟩
  have hpos : 0 < Module.finrank ℝ V := by
    rw [hdim]
    exact Nat.succ_pos k
  let : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_pos hpos
  filter_upwards
    [eventually_le_testFunctions_inter_ball hV] with n hn
  exact ⟨V, hn, hdim, hE⟩

/-! ### Ball exhaustion -/

/-- The truncated eigenvalues are nonincreasing on a tail. -/
theorem eventually_eigenvalue_inter_ball_antitone
    (hne : ∀ᶠ n : ℕ in atTop,
      (dirichletUpperBounds
        (U ∩ Metric.ball 0 (n : ℝ)) k).Nonempty)
    (hball : ∀ n : ℕ, ∀ m ∈ dirichletUpperBounds
      (U ∩ Metric.ball 0 (n : ℝ)) k, 0 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, n ≤ j →
      eigenvalue (U ∩ Metric.ball 0 (j : ℝ)) k ≤
        eigenvalue (U ∩ Metric.ball 0 (n : ℝ)) k := by
  filter_upwards [hne] with n hn
  intro j hj
  refine eigenvalue_anti_domain ?_ hn (hball j)
  have hr : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  exact fun x hx => ⟨hx.1, Metric.ball_subset_ball hr hx.2⟩

/-- Dirichlet eigenvalues converge under exhaustion by balls,
using the test-function min-max definition from the smooth test space. -/
theorem tendsto_eigenvalue_inter_ball
    (U : Set (Space d)) (k : ℕ)
    (hne : ∀ᶠ n : ℕ in atTop,
      (dirichletUpperBounds
        (U ∩ Metric.ball 0 (n : ℝ)) k).Nonempty)
    (hU : ∀ m ∈ dirichletUpperBounds U k, 0 ≤ m)
    (hball : ∀ n : ℕ, ∀ m ∈ dirichletUpperBounds
      (U ∩ Metric.ball 0 (n : ℝ)) k, 0 ≤ m) :
    Tendsto
      (fun n : ℕ =>
        eigenvalue (U ∩ Metric.ball 0 (n : ℝ)) k)
      atTop (𝓝 (eigenvalue U k)) := by
  have hneU : (dirichletUpperBounds U k).Nonempty := by
    obtain ⟨n, hn⟩ := hne.exists
    exact hn.mono
      (dirichletUpperBounds_mono Set.inter_subset_left k)

  refine tendsto_order.mpr ⟨?_, ?_⟩

  · -- Every strict lower bound for the limit eventually holds.
    intro a ha
    filter_upwards [hne] with n hn
    exact ha.trans_le
      (eigenvalue_anti_domain Set.inter_subset_left hn hU)

  · -- Choose an admissible bound strictly below b on U.
    intro b hb
    unfold eigenvalue at hb
    obtain ⟨m, hm, hmb⟩ := exists_lt_of_csInf_lt hneU hb
    filter_upwards
      [eventually_mem_dirichletUpperBounds_inter_ball hm]
      with n hn
    exact (eigenvalue_le_of_mem hn (hball n)).trans_lt hmb


end HeatDomain
