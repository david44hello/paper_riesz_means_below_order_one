-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Normalize the eigenfunction series and bound the spectral counting function.
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainHeatKernel
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti TauCeti.Manifold
  TopologicalSpace

open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace
  Topology

namespace HeatDomain
open PaperLib.RiemannianGeometry

/-- An integrable diagonal expansion in normalized L² eigenfunctions
has summable weights, whose sum is the diagonal integral. -/
theorem hasSum_integral_of_hilbertBasis_diagonal
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (φ : ℕ → X → ℝ)
    (hbφ : ∀ k, (b k : X → ℝ) =ᵐ[μ] φ k)
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    {D : X → ℝ} (hD : Integrable D μ)
    (hdiag : ∀ᵐ x ∂μ,
      HasSum (fun k ↦ w k * φ k x * φ k x) (D x)) :
    HasSum w (∫ x, D x ∂μ) := by
  let f : ℕ → X → ℝ := fun k x ↦ w k * φ k x * φ k x

  have hf0 (k : ℕ) (x : X) : 0 ≤ f k x := by
    dsimp only [f]
    rw [mul_assoc]
    exact mul_nonneg (hw k) (mul_self_nonneg _)

  have hint (k : ℕ) : Integrable (f k) μ := by
    refine (((Lp.memLp (b k)).integrable_sq).const_mul (w k)).congr ?_
    filter_upwards [hbφ k] with x hx
    change w k * (b k x) ^ 2 = w k * φ k x * φ k x
    rw [hx, sq, mul_assoc]

  have hmass (k : ℕ) : (∫ x, f k x ∂μ) = w k := by
    calc
      (∫ x, f k x ∂μ) = w k * ⟪b k, b k⟫_ℝ := by
        rw [L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hbφ k] with x hx
        dsimp only [f]
        rw [hx, RCLike.inner_apply, conj_trivial, mul_assoc]
      _ = w k := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k,
          one_pow, mul_one]

  have hseries : ∀ᵐ x ∂μ, HasSum (fun k ↦ f k x) (D x) :=
    hdiag

  -- Every finite sum of weights is bounded by the diagonal integral.
  have hs : Summable w := by
    refine summable_of_sum_le (c := ∫ x, D x ∂μ) hw fun F ↦ ?_
    calc
      (∑ k ∈ F, w k) =
          ∫ x, (∑ k ∈ F, f k x) ∂μ := by
        rw [integral_finsetSum F (fun k _ ↦ hint k)]
        exact Finset.sum_congr rfl fun k _ ↦ (hmass k).symm
      _ ≤ ∫ x, D x ∂μ := by
        refine integral_mono_ae
          (integrable_finsetSum F fun k _ ↦ hint k) hD ?_
        filter_upwards [hseries] with x hx
        exact (hx.summable.sum_le_tsum F
          (fun k _ ↦ hf0 k x)).trans_eq hx.tsum_eq

  -- Nonnegativity turns summability of weights into absolute
  -- summability of the integrals.
  have hnorm (k : ℕ) (x : X) : ‖f k x‖ = f k x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 k x)]

  have habs : Summable (fun k ↦ ∫ x, ‖f k x‖ ∂μ) := by
    simp_rw [hnorm, hmass]
    exact hs

  have hD_eq : D =ᵐ[μ] fun x ↦ ∑' k, f k x :=
    hseries.mono fun x hx ↦ hx.tsum_eq.symm

  -- The interchange is now justified by absolute summability.
  rw [integral_congr_ae hD_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      hint habs]
  simp_rw [hmass]
  exact hs.hasSum

/-- Any finite collection of eigenvalues below `L` is controlled
by its heat sum. -/
theorem finset_card_le_exp_mul_heatSum
    {eig : ℕ → ℝ} {t Z : ℝ}
    (ht : 0 < t)
    (hs : HasSum (fun k ↦ Real.exp (-eig k * t)) Z)
    (L : ℝ) (F : Finset ℕ)
    (hF : ∀ k ∈ F, eig k ≤ L) :
    (F.card : ℝ) ≤ Real.exp (L * t) * Z := by
  refine (inv_mul_le_iff₀ (Real.exp_pos (L * t))).mp ?_
  calc
    (Real.exp (L * t))⁻¹ * (F.card : ℝ) =
        ∑ _ ∈ F, Real.exp (-L * t) := by
      rw [Finset.sum_const, nsmul_eq_mul, neg_mul,
        Real.exp_neg, mul_comm]
    _ ≤ ∑ k ∈ F, Real.exp (-eig k * t) := by
      refine Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (hF k hk)) ht.le
    _ ≤ Z :=
      (hs.summable.sum_le_tsum F
        (fun _ _ ↦ (Real.exp_pos _).le)).trans_eq hs.tsum_eq

/-- Finiteness and the heat-trace upper bound for the spectral
counting function, with multiplicity. -/
theorem spectralCount_le_exp_mul_heatSum
    {eig : ℕ → ℝ} {t Z : ℝ}
    (htop : Tendsto eig atTop atTop)
    (ht : 0 < t)
    (hs : HasSum (fun k ↦ Real.exp (-eig k * t)) Z)
    (L : ℝ) :
    {k : ℕ | eig k ≤ L}.Finite ∧
      ({k : ℕ | eig k ≤ L}.ncard : ℝ) ≤
        Real.exp (L * t) * Z := by
  have hfin : {k : ℕ | eig k ≤ L}.Finite := by
    obtain ⟨N, hN⟩ :=
      (htop.eventually_gt_atTop L).exists_forall_of_atTop
    refine (Set.finite_Iio N).subset fun k (hk : eig k ≤ L) ↦ ?_
    change k < N
    exact lt_of_not_ge fun h ↦ (hN k h).not_ge hk

  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finset_card_le_exp_mul_heatSum ht hs L hfin.toFinset
    fun _ hk ↦ (Set.Finite.mem_toFinset hfin).mp hk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E
    (fun x : M ↦ TangentSpace I x)]

/-- The Dirichlet heat trace and its spectral counting bound on
a nonempty precompact open manifold domain. -/
theorem exists_domainHeatTrace_and_counting
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty)
    (hΩ : IsCompact (closure (Ω : Set M))) :
    ∃ (b : HilbertBasis ℕ ℝ
          (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (eig : ℕ → ℝ) (u : ℕ → DomainH10 I Ω),
      Monotone eig ∧
      (∀ k, 0 ≤ eig k) ∧
      Tendsto eig atTop atTop ∧
      (∀ k, DomainH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : DomainH10 I Ω),
        DomainH10.dirichletForm (u k) v =
          eig k * ⟪b k, DomainH10.toLpRestrict I Ω v⟫_ℝ) ∧
      (∀ {s : ℝ}, 0 ≤ s → ∀ k,
        dirichletHeatSemigroup I hdim Ω hne hΩ s (b k) =
          Real.exp (-eig k * s) • b k) ∧
      ∀ {t : ℝ}, 0 < t →
        IntegrableOn
          (fun x ↦ domainHeatKernel I hdim Ω hne hΩ x x t)
          (Ω : Set M) (riemannianVolume I M) →
        let Z := ∫ x in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ x x t
            ∂riemannianVolume I M
        Summable (fun k ↦ Real.exp (-eig k * t)) ∧
        Z = (∑' k : ℕ, Real.exp (-eig k * t)) ∧
        ∀ L : ℝ,
          {k : ℕ | eig k ≤ L}.Finite ∧
          ({k : ℕ | eig k ≤ L}.ncard : ℝ) ≤
            Real.exp (L * t) * Z := by
  obtain ⟨b, eig, u, φ, hmono, hnn, htop, hJu, hweak,
    hres, _, hbφ, _, hkernel, _, _⟩ :=
    exists_eigenbasis_domainHeatKernel I hdim Ω hne hΩ

  refine ⟨b, eig, u, hmono, hnn, htop, hJu, hweak, ?_, ?_⟩

  · intro s hs k
    exact dirichletHeatSemigroup_apply_eigenbasis
      I hdim Ω hne hΩ b eig hnn hres hs k

  intro t ht hD Z

  have hsum :
      HasSum (fun k ↦ Real.exp (-eig k * t)) Z := by
    refine hasSum_integral_of_hilbertBasis_diagonal
      (D := fun x ↦ domainHeatKernel I hdim Ω hne hΩ x x t)
      b φ hbφ
      (fun k ↦ Real.exp (-eig k * t))
      (fun _ ↦ (Real.exp_pos _).le)
      hD ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet]
      with x hx
    obtain ⟨hs, heq⟩ := hkernel x hx x hx ht
    rw [heq]
    exact hs.hasSum

  exact ⟨hsum.summable, hsum.tsum_eq.symm,
    spectralCount_le_exp_mul_heatSum htop ht hsum⟩

end HeatDomain
