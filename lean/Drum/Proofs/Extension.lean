-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Recovery
public import Drum.Proofs.UpperTrial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier
open ObstacleTrial
variable {d : ℕ} {S U K : Set (Euc d)} {v w : ℕ → Euc d → ℝ}
  {f g : Euc d → ℝ} {F : ℕ → Euc d → ℝ} {A : ℝ}

theorem core_form (hv : Modes S v) (hf : f ∈ testFunctions S) :
    HasSum (coeffSq S v f) (mass f + energy f) := by
  obtain ⟨h,h'⟩ := hv.parseval f hf
  unfold coeffSq
  simpa only [add_mul,one_mul] using h.add h'

theorem core_approx (hw : Modes U w) (j : ℕ) (hf : f ∈ testFunctions U) :
    HasSum (coeffSq U w (f-w j))
      (mass f + energy f + (1 + dirichletEig0 U j) * (1 - 2 * l2Inner (w j) f)) := by
  have h := core_form hw hf
  have hx := hasSum_ite_eq j ((1+dirichletEig0 U j) * (1 - 2 * l2Inner (w j) f))
  refine (h.add hx).congr_fun ?_
  intro i
  simp only [coeffSq, inner_sub (hw.lp i) (memTest hf) (hw.lp j), hw.orth]
  by_cases hij : i = j
  · subst i
    simp
    <;> ring
  · simp [hij, Ne.symm hij]

theorem form_fatou (hv : Modes S v) (hc : Converges F f) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 A))
    (hb : ∀ n, ∀ I : Finset ℕ, ∑ i ∈ I, coeffSq S v (F n) i ≤ a n) :
    Summable (coeffSq S v f) ∧ formNormSq S v f ≤ A := by
  have hs (I : Finset ℕ) : ∑ i ∈ I, coeffSq S v f i ≤ A := by
    have hlim : Tendsto (fun n => ∑ i ∈ I, coeffSq S v (F n) i) atTop
        (𝓝 (∑ i ∈ I, coeffSq S v f i)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (((Converges.fixed (hv.lp i)).ip hc).pow 2).const_mul _
    exact le_of_tendsto_of_tendsto hlim ha (Eventually.of_forall fun n => hb n I)
  have hi := summable_of_sum_le (coeff_nonneg S v f) hs
  exact ⟨hi, hi.tsum_le_of_sum_le hs⟩

theorem form_fatou_test (hv : Modes S v) (hc : Converges F f)
    (hm : ∀ n, F n ∈ testFunctions S)
    (ha : Tendsto (fun n => mass (F n) + energy (F n)) atTop (𝓝 A)) :
    Summable (coeffSq S v f) ∧ formNormSq S v f ≤ A := by
  apply form_fatou hv hc _ ha
  intro n I
  have h := core_form hv (hm n)
  exact (h.summable.sum_le_tsum I (fun i _ => coeff_nonneg _ _ _ i)).trans_eq h.tsum_eq

theorem form_sub_limit (hv : Modes S v) (hc : Converges F f)
    (hg : MemLp g 2) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 A))
    (hb : ∀ n, HasSum (coeffSq S v (F n - g)) (a n)) :
    Summable (coeffSq S v (f-g)) ∧ formNormSq S v (f-g) ≤ A := by
  have hconv : Converges (fun n => F n - g) (f-g) := by
    refine ⟨fun n => (hc.lp n).sub hg, hc.lim.sub hg, ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hc.dist
  apply form_fatou hv hconv _ ha
  intro n I
  exact ((hb n).summable.sum_le_tsum I (fun i _ => coeff_nonneg _ _ _ i)).trans_eq (hb n).tsum_eq

theorem core_sub_transfer (hsub : U ⊆ S) (hf : f ∈ testFunctions U) : f ∈ testFunctions S :=
  ⟨hf.1,hf.2.1,hf.2.2.trans hsub⟩

theorem form_young (hv : Modes S v) (hf : MemLp f 2) (hg : MemLp g 2)
    (hfi : Summable (coeffSq S v f)) (hgi : Summable (coeffSq S v g))
    (hd : Summable (coeffSq S v (f-g))) {t : ℝ} (ht : 0 < t) :
    formNormSq S v g ≤ (1+t)*formNormSq S v f + (1+t⁻¹)*formNormSq S v (f-g) := by
  refine hasSum_le (fun i => ?_) hgi.hasSum ((hfi.hasSum.mul_left (1+t)).add
    (hd.hasSum.mul_left (1+t⁻¹)))
  simp only [coeffSq, inner_sub (hv.lp i) hf hg]
  let a := l2Inner (v i) f
  let b := l2Inner (v i) g
  have h1 : b^2 ≤ (1+t)*a^2 + (1+t⁻¹)*(a-b)^2 := by
    field_simp
    nlinarith only [sq_nonneg ((1+t)*a-b)]
  unfold a b at h1
  nlinarith only [mul_le_mul_of_nonneg_left h1
    (add_nonneg zero_le_one (dirichletEig0_nonneg S i))]

/-- Restriction of the variational infimum to the smaller form domain
preserves the form energy of a zero-extended mode. -/
theorem mode_transfer (hv : Modes S v) (hw : Modes U w) (j : ℕ) (hsub : U ⊆ S)
    (hsupp : OnSet U (w j)) :
    HasSum (coeffSq S v (w j)) (1 + dirichletEig0 U j) ∧
    ∀ K : Set (Euc d), K ⊆ S \ U → Recovers S v K (w j) := by
  obtain ⟨F,hF,hc,he⟩ := hw.core j
  have hconv : Converges F (w j) := ⟨fun n => memTest (hF n), hw.lp j, hc⟩
  have hbig (n) := core_sub_transfer hsub (hF n)
  let A := 1 + dirichletEig0 U j
  let a (n : ℕ) := mass (F n) + energy (F n)
  have ha : Tendsto a atTop (𝓝 A) := by
    have h := hconv.norm.add he
    rw [hw.normal] at h
    exact h
  let r (n : ℕ) := a n + A * (1 - 2 * l2Inner (w j) (F n))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hp := (Converges.fixed (hw.lp j)).ip hconv
    rw [inner_self, hw.normal] at hp
    have hh := ha.add (((hp.const_mul 2).const_sub 1).const_mul A)
    rwa [show A + A*(1-2*1) = 0 by ring] at hh
  have hr' (n) : HasSum (coeffSq U w (F n - w j)) (r n) := core_approx hw j (hF n)
  obtain ⟨hs,hle⟩ := form_fatou_test hv hconv hbig ha
  have hd (n : ℕ) : Summable (coeffSq S v (w j - F n)) ∧
      formNormSq S v (w j - F n) ≤ 2 * r n := by
    have ht : Tendsto (fun m => 2 * (r m + r n)) atTop (𝓝 (2 * r n)) := by
      simpa only [zero_add] using (hr.add_const (r n)).const_mul 2
    have hc' : Converges (fun m => F m - F n) (w j - F n) := by
      refine ⟨fun m => (hconv.lp m).sub (hconv.lp n), (hw.lp j).sub (hconv.lp n), ?_⟩
      simpa only [sub_sub_sub_cancel_right] using hconv.dist
    apply form_fatou hv hc' _ ht
    intro m I
    have hf := (testFunctions U).sub_mem (hF m) (hF n)
    have hsum := core_form hv (core_sub_transfer hsub hf)
    have hu := core_form hw hf
    have h := (coeff_sub hw ((hconv.lp m).sub (hw.lp j)) ((hconv.lp n).sub (hw.lp j))
      (hr' m).summable (hr' n).summable).2
    rw [sub_sub_sub_cancel_right] at h
    unfold formNormSq at h
    rw [hu.tsum_eq, (hr' m).tsum_eq, (hr' n).tsum_eq] at h
    exact ((hsum.summable.sum_le_tsum I (fun i _ => coeff_nonneg _ _ _ i)).trans_eq
      hsum.tsum_eq).trans h
  have hge : A ≤ formNormSq S v (w j) := by
    have hx : ∀ t : ℝ, 0 < t → A ≤ (1+t)*formNormSq S v (w j) := by
      intro t ht
      have htend : Tendsto (fun n => (1+t)*formNormSq S v (w j) + (1+t⁻¹)*(2*r n))
          atTop (𝓝 ((1+t)*formNormSq S v (w j))) := by
        simpa only [mul_zero, add_zero] using
          (((hr.const_mul 2).const_mul (1+t⁻¹)).const_add ((1+t)*formNormSq S v (w j)))
      refine le_of_tendsto_of_tendsto ha htend (Eventually.of_forall fun n => ?_)
      have hn := core_form hv (hbig n)
      have hz : a n = formNormSq S v (F n) := hn.tsum_eq.symm
      rw [hz]
      exact (form_young hv (hw.lp j) (hconv.lp n) hs hn.summable (hd n).1 ht).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd n).2 (by positivity)))
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hlim := (hid.const_add 1).mul_const (formNormSq S v (w j))
    rw [add_zero, one_mul] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t h using hx t h
  have hsum : HasSum (coeffSq S v (w j)) A := by
    rw [← le_antisymm hle hge]
    exact hs.hasSum
  refine ⟨hsum, ?_⟩
  intro K hK
  refine ⟨hw.lp j,hs,?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨F n,hbig n,?_,(hd n).1,(hd n).2.trans (by linarith)⟩
  intro x hx
  have hf : F n x = 0 := by
    by_contra h
    exact (hK hx).2 ((hF n).2.2 (subset_tsupport _ (Function.mem_support.mpr h)))
  exact hf.trans (hsupp.2 x (hK hx).2).symm

theorem extension_of_domain_modes
    {D D' : ℝ → Euc d → ℝ}
    (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (hU : IsFiniteVolOpen U)
    (hv : DomainModes D S v) (hw : DomainModes D' U w) (hsub : U ⊆ S) :
    Extension S U v w := by
  have hm := hv.expansion.modes hd hS
  have hm' := hw.expansion.modes hd hU
  constructor
  · intro i
    have h := (mode_transfer hm hm' i hsub (hw.support i)).1
    have hc := hv.complete _ ((hw.support i).enlarge hsub)
    rw [hm'.normal] at hc
    have hq := h.sub hc
    unfold coeffSq at hq
    simpa only [add_mul, one_mul, add_sub_cancel_left] using hq
  · intro K _ hk i
    exact (mode_transfer hm hm' i hsub (hw.support i)).2 K hk

/-- Only single-domain spectral data are needed. The projections and
estimates for every pair of nested open sets follow in the proof. -/
def BasisLaw (D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (Euc d), IsFiniteVolOpen S →
    ∃ v, DomainModes (D d S) S v

theorem resolution_of_basis_law {D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ}
    (hb : BasisLaw D) : SpectralResolution D := by
  intro d hd S hS
  obtain ⟨v,hv⟩ := hb d hd S hS
  refine ⟨v,hv,?_⟩
  intro U hU hsub
  obtain ⟨w,hw⟩ := hb d hd U hU
  exact ⟨w,hw,extension_of_domain_modes (by omega) hS hU hv hw hsub⟩

theorem obstacle_of_basis {D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ}
    (hh : HeatComparison) (hc : CountError) (hs : StrictCountBound)
    (hdg : DiagonalBounds D) (hb : BasisLaw D) : Obstacle := by
  have h := resolution_of_basis_law hb
  exact obstacle_of_trials hh hc hs
    (projectionFrames_of_bounds hdg (frame_of_basis (basis_of_resolution h)))
    (obstacleTrials_proof dirichletExpansion_proof)

/-- A spectral expansion together with the two free heat comparisons.
The edition including the heat library supplies both comparisons. -/
def DiagonalResolution : Prop :=
  ∃ D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ, DiagonalBounds D ∧ BasisLaw D

theorem obstacle_of_diagonal (hh : HeatComparison) (hc : CountError) (hs : StrictCountBound)
    (h : DiagonalResolution) : Obstacle := by
  obtain ⟨_, hdg, hb⟩ := h
  exact obstacle_of_basis hh hc hs hdg hb

end Barrier

end Drum
end
