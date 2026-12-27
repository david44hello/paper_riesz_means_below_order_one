-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Frame
public import Drum.Proofs.ObstacleTrial

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier
open ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {v w : ℕ → Euc d → ℝ} {f g : Euc d → ℝ}

def coeffSq (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (f : Euc d → ℝ) (i : ℕ) :=
  (1 + dirichletEig0 S i) * l2Inner (v i) f ^ 2

def formNormSq (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (f : Euc d → ℝ) :=
  ∑' i, coeffSq S v f i

theorem coeff_nonneg (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (f : Euc d → ℝ) (i : ℕ) :
    0 ≤ coeffSq S v f i := mul_nonneg
      (add_nonneg zero_le_one (dirichletEig0_nonneg S i)) (sq_nonneg _)

/-- Approximation on the smooth core in form norm with prescribed values on K. -/
structure Recovers (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (K : Set (Euc d))
    (f : Euc d → ℝ) : Prop where
  lp : MemLp f 2
  finite : Summable (coeffSq S v f)
  close : ∀ ε : ℝ, 0 < ε → ∃ u ∈ testFunctions S, EqOn u f K ∧
    Summable (coeffSq S v (f-u)) ∧ formNormSq S v (f-u) ≤ ε

theorem pair_smul {u : Euc d → ℝ} (c : ℝ) :
    l2Inner u (c • f) = c * l2Inner u f := by
  unfold l2Inner
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

theorem coeff_smul (S : Set (Euc d)) (v : ℕ → Euc d → ℝ)
    (f : Euc d → ℝ) (c : ℝ) (i : ℕ) :
    coeffSq S v (c • f) i = c ^ 2 * coeffSq S v f i := by
  rw [coeffSq, coeffSq, pair_smul, mul_pow, mul_left_comm]

theorem Recovers.smul (hf : Recovers S v K f) (c : ℝ) : Recovers S v K (c • f) := by
  refine ⟨hf.lp.const_smul c, ?_, ?_⟩
  · simpa only [funext (coeff_smul S v f c)] using hf.finite.mul_left (c^2)
  intro ε he
  obtain ⟨u, hu, heq, hi, hbd⟩ := hf.close (ε / (1+c^2)) (by positivity)
  refine ⟨c • u, (testFunctions S).smul_mem c hu, fun x hx => ?_, ?_, ?_⟩
  · simp [heq hx]
  · rw [← smul_sub, funext (coeff_smul S v _ c)]
    exact hi.mul_left _
  · rw [← smul_sub, formNormSq, funext (coeff_smul S v _ c), tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg c)).trans
      (by rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1+c^2)]; nlinarith)

theorem coeff_sub_le (h : Modes S v) (hf : MemLp f 2) (hg : MemLp g 2) (i : ℕ) :
    coeffSq S v (f-g) i ≤ 2 * (coeffSq S v f i + coeffSq S v g i) := by
  simp only [coeffSq, inner_sub (h.lp i) hf hg, ← mul_add, mul_left_comm 2 (1 + dirichletEig0 S i)]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (dirichletEig0_nonneg _ _))
  nlinarith [sq_nonneg (l2Inner (v i) f + l2Inner (v i) g)]

theorem coeff_sub (h : Modes S v) (hf : MemLp f 2) (hg : MemLp g 2)
    (hfi : Summable (coeffSq S v f)) (hgi : Summable (coeffSq S v g)) :
    Summable (coeffSq S v (f-g)) ∧
    formNormSq S v (f-g) ≤ 2*(formNormSq S v f + formNormSq S v g) := by
  have hm := (hfi.add hgi).mul_left (2:ℝ)
  have hi := Summable.of_nonneg_of_le (coeff_nonneg S v (f-g)) (coeff_sub_le h hf hg) hm
  refine ⟨hi, (hi.tsum_le_tsum (coeff_sub_le h hf hg) hm).trans_eq ?_⟩
  rw [tsum_mul_left, hfi.tsum_add hgi]
  rfl

theorem Recovers.sub (h : Modes S v) (hf : Recovers S v K f) (hg : Recovers S v K g) :
    Recovers S v K (f-g) := by
  refine ⟨hf.lp.sub hg.lp, (coeff_sub h hf.lp hg.lp hf.finite hg.finite).1, ?_⟩
  intro ε he
  obtain ⟨u, hu, heu, hiu, hbu⟩ := hf.close (ε/4) (by positivity)
  obtain ⟨w, hw, hew, hiw, hbw⟩ := hg.close (ε/4) (by positivity)
  have hh := coeff_sub h (hf.lp.sub (memTest hu)) (hg.lp.sub (memTest hw)) hiu hiw
  refine ⟨u-w, (testFunctions S).sub_mem hu hw, fun x hx => ?_, ?_⟩
  · simp [heu hx, hew hx]
  · rw [show f-g-(u-w) = f-u-(g-w) by abel]
    exact ⟨hh.1, hh.2.trans (by linarith)⟩

theorem Recovers.add (h : Modes S v) (hf : Recovers S v K f) (hg : Recovers S v K g) :
    Recovers S v K (f+g) := by
  simpa using Recovers.sub h hf (hg.smul (-1))

theorem Recovers.zero (S K : Set (Euc d)) (v : ℕ → Euc d → ℝ) : Recovers S v K 0 := by
  have he : coeffSq S v 0 = fun _ => 0 := by
    ext i
    simp [coeffSq, l2Inner]
  exact ⟨MemLp.zero, by rw [he]; exact summable_zero,
    fun ε hε => ⟨0,(testFunctions S).zero_mem,(fun _ _ => rfl), by simp [he],
      by simp [formNormSq,he,hε.le]⟩⟩

theorem recovers_proj (h : Modes S v) (hw : ∀ i ∈ low U, Recovers S v K (w i))
    (f : Euc d → ℝ) : Recovers S v K (proj U w f) := by
  unfold proj
  have hS : ∀ I : Finset ℕ, I ⊆ low U → Recovers S v K (∑ i ∈ I, l2Inner f (w i) • w i) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact fun _ => Recovers.zero S K v
    | @insert i I hi ih =>
      intro hs
      rw [Finset.sum_insert hi]
      exact Recovers.add h ((hw i (hs (Finset.mem_insert_self _ _))).smul _)
        (ih ((Finset.subset_insert i I).trans hs))
  exact hS _ (Finset.Subset.refl _)
theorem recovers_test_bound (h : Modes S v) (hf : Recovers S v K f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ testFunctions S, EqOn u f K ∧ mass u + energy u ≤ formNormSq S v f + ε := by
  let A := formNormSq S v f
  have ha : 0 ≤ A := tsum_nonneg (coeff_nonneg S v f)
  have ht : Tendsto (fun t : ℝ => (1+t)*A + (t^2+t)) (𝓝[>] 0) (𝓝 A) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hid.const_add 1).mul_const A).add ((hid.pow 2).add hid)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, ht'⟩ := (hp.and (ht.eventually (gt_mem_nhds (lt_add_of_pos_right A hε)))).exists
  obtain ⟨u,hu,he,hi,hb⟩ := hf.close (t^2) (sq_pos_of_pos ht0)
  obtain ⟨hm,hg⟩ := h.parseval u hu
  refine ⟨u,hu,he,?_⟩
  have hlim := (hf.finite.hasSum.mul_left (1+t)).add (hi.hasSum.mul_left (1+t⁻¹))
  have hcmp : mass u + energy u ≤ (1+t)*A + (1+t⁻¹)*formNormSq S v (f-u) := by
    refine hasSum_le (fun i => ?_) (hm.add hg) hlim
    have hc := inner_sub (h.lp i) hf.lp (memTest hu)
    simp only [coeffSq, hc]
    let a := l2Inner (v i) f
    let b := l2Inner (v i) u
    have hnon : 0 ≤ 1 + dirichletEig0 S i :=
      add_nonneg zero_le_one (dirichletEig0_nonneg _ _)
    have h1 : b^2 ≤ (1+t) * a^2 + (1+t⁻¹)*(a-b)^2 := by
      field_simp
      nlinarith only [sq_nonneg ((1+t)*a-b)]
    unfold a b at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 hnon]
  have hn := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+t⁻¹ by positivity)
  rw [show (1+t⁻¹)*t^2 = t^2+t by field_simp] at hn
  change _ ≤ A + ε
  exact hcmp.trans ((add_le_add le_rfl hn).trans ht'.le)

/-- Recovery of the projection difference follows by taking differences
and finite linear combinations of individual smooth core approximations. -/
theorem scalar_of_modes (h : Modes S v)
    (hv : ∀ K : Set (Euc d), IsCompact K → K ⊆ S → ∀ i, Recovers S v K (v i))
    (hw : ∀ K : Set (Euc d), IsCompact K → K ⊆ S \ U → ∀ i ∈ low U, Recovers S v K (w i))
    (hsupp : ∀ i ∈ low U, OnSet U (w i)) : ScalarRecovery S U v w := by
  have hrec (j) (K : Set (Euc d)) (hk : IsCompact K) (hk' : K ⊆ S \ U) :
      Recovers S v K (v j - proj U w (v j)) :=
    Recovers.sub h (hv K hk (hk'.trans Set.diff_subset) j) (recovers_proj h (hw K hk hk') _)
  intro j
  refine ⟨_, (hrec j ∅ isCompact_empty (empty_subset _)).finite.hasSum, ?_⟩
  intro K hk hk' ε hε
  obtain ⟨u,hu,he,ha⟩ := recovers_test_bound h (hrec j K hk hk') hε
  refine ⟨u,hu,fun x hx => ?_,ha⟩
  have hz : proj U w (v j) x = 0 :=
    (OnSet.finite (low U) (fun i => l2Inner (v j) (w i)) hsupp).2 x (hk' hx).2
  rw [he hx, Pi.sub_apply, hz, sub_zero]

/-- Spectral and local regularity facts for an individual Dirichlet domain.
The approximants agree with a smooth eigenmode on an interior compact set.
No count, threshold, capacity, or trace inequality occurs here. -/
structure DomainModes (D : ℝ → Euc d → ℝ) (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) : Prop where
  expansion : ObstacleTrial.Expansion S v
  support : ∀ i, OnSet S (v i)
  complete : ∀ f, OnSet S f → HasSum (fun j => l2Inner (v j) f ^ 2) (mass f)
  diagonal : ∀ t : ℝ, 0 < t → ∀ x, HasSum
    (fun j => Real.exp (-t * dirichletEig0 S j) * v j x ^ 2) (D t x)
  interior : ∀ K : Set (Euc d), IsCompact K → K ⊆ S → ∀ i, Recovers S v K (v i)

/-- Zero extension of a smaller Dirichlet eigenmode preserves its form
energy. It is approximable in the larger form norm by tests vanishing
on compact subsets of the omitted part. -/
def Extension (S U : Set (Euc d)) (v w : ℕ → Euc d → ℝ) : Prop :=
  (∀ i, HasSum (fun j => dirichletEig0 S j * l2Inner (v j) (w i)^2) (dirichletEig0 U i)) ∧
  ∀ K : Set (Euc d), IsCompact K → K ⊆ S \ U → ∀ i, Recovers S v K (w i)

def SpectralResolution (D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (Euc d), IsFiniteVolOpen S →
    ∃ v, DomainModes (D d S) S v ∧
      ∀ U : Set (Euc d), IsFiniteVolOpen U → U ⊆ S →
        ∃ w, DomainModes (D d U) U w ∧ Extension S U v w

theorem basis_of_resolution {D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ}
    (hspec : SpectralResolution D) : BasisInput D := by
  intro d hd S U hS hu hsub
  have hd' : 1 ≤ d := by omega
  obtain ⟨v,hv,hsmall⟩ := hspec d hd S hS
  have hm := hv.expansion.modes hd' hS
  have hw : ∃ w : ℕ → Euc d → ℝ, LowModes U w ∧
      (∀ i ∈ low U, HasSum (fun j => dirichletEig0 S j * l2Inner (v j) (w i)^2)
        (dirichletEig0 U i)) ∧
      ∀ K : Set (Euc d), IsCompact K → K ⊆ S \ U → ∀ i ∈ low U, Recovers S v K (w i) := by
    rcases U.eq_empty_or_nonempty with h | h
    · have he : low U = ∅ := by simp [h, low, strictCount]
      refine ⟨0, ⟨?_,?_⟩,?_,?_⟩ <;> simp [he]
    have hU : IsFiniteVolOpen U :=
      ⟨hu, hu.measure_pos volume h, (measure_mono hsub).trans_lt hS.2.2⟩
    obtain ⟨w,hw,he,hr⟩ := hsmall U hU hsub
    exact ⟨w, ⟨fun i _ => hw.support i,
      fun i _ j _ => (hw.expansion.modes hd' hU).orth i j⟩, fun i _ => he i,
      fun K hk hk' i _ => hr K hk hk' i⟩
  obtain ⟨w,hw,he,hr⟩ := hw
  exact ⟨v,w,hm,hw,hv.support,hv.complete,he,fun t ht x _ => hv.diagonal t ht x,
    scalar_of_modes hm hv.interior hr hw.onSet⟩

end Barrier

end Drum
end
