-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseOscillation

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n N : ℕ} {B : Set (Euc n)} {η : ℝ}

def AccurateOn (μ : Measure (Euc n)) (B : Set (Euc n)) (η : ℝ) (S : Sample n N) : Prop :=
  ∀ (g : Euc n → ℝ) (e : ℝ), IntegrableOn g B μ → 0 ≤ e →
    (∀ p ∈ B, ∀ q ∈ B, dist p q < η → |g p - g q| ≤ e) →
    |S.sum g - (∫ p in B, g p ∂μ)| ≤ e * μ.real B

def Sample.cons (S : Sample n N) (p : Euc n) (s : ℝ) (hp : ‖p‖ < 1) (hs : 0 ≤ s) :
    Sample n (N+1) where
  p := Fin.cons p S.p
  weight := Fin.cons s S.weight
  mem := by intro j; cases j using Fin.cases <;> simp [hp, S.mem]
  nonneg := by intro j; cases j using Fin.cases <;> simp [hs, S.nonneg]

theorem Sample.cons_sum (S : Sample n N) (p : Euc n) (s : ℝ)
    (hp : ‖p‖ < 1) (hs : 0 ≤ s) (g : Euc n → ℝ) :
    (S.cons p s hp hs).sum g = s * g p + S.sum g := by
  simp [Sample.sum, Sample.cons, Fin.sum_univ_succ]

/-- Finite disjointization of a cover. Centers may lie outside the cells
but belong to the original compact set. The same sample works for every
test with the specified oscillation bound. -/
private theorem rule_aux (μ : Measure (Euc n)) (hB : B ⊆ Metric.ball 0 1)
    {D : Set (Euc n)} (hD : D ⊆ B) (hD' : D.Finite)
    (C : Set (Euc n)) (hC : MeasurableSet C) (hCB : C ⊆ B) (hμ : μ C < ⊤)
    (hc : C ⊆ ⋃ p ∈ D, Metric.ball p η) :
    ∃ N, ∃ S : Sample n N, ∀ (g : Euc n → ℝ) (e : ℝ), IntegrableOn g C μ → 0 ≤ e →
      (∀ p ∈ B, ∀ q ∈ B, dist p q < η → |g p - g q| ≤ e) →
      |S.sum g - (∫ p in C, g p ∂μ)| ≤ e * μ.real C := by
  induction D, hD' using Set.Finite.induction_on generalizing C with
  | empty =>
    have he : C = ∅ := by simpa using hc
    refine ⟨0, ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, ?_⟩
    intro g e _ _ _
    simp [he, Sample.sum]
  | @insert p D _ _ ih =>
    let V := Metric.ball p η
    have hm : MeasurableSet V := Metric.isOpen_ball.measurableSet
    have hpB := hD (Set.mem_insert p D)
    have hp : ‖p‖ < 1 := by simpa [Metric.mem_ball] using hB hpB
    have he : C \ V ⊆ ⋃ q ∈ D, Metric.ball q η := by
      intro x hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp (hc hx.1)
      obtain ⟨hq',hx'⟩ := mem_iUnion.mp hq
      rcases hq' with rfl | hq'
      · exact (hx.2 hx').elim
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hq',hx'⟩⟩
    obtain ⟨N,S,hs⟩ := ih (fun _ h => hD (mem_insert_of_mem _ h)) (C \ V) (hC.diff hm)
      (sdiff_subset.trans hCB) ((measure_mono sdiff_subset).trans_lt hμ) he
    refine ⟨N+1,S.cons p (μ.real (C ∩ V)) hp measureReal_nonneg, ?_⟩
    intro g e hi he' hg
    have hj := hi.mono_set (show C ∩ V ⊆ C from inter_subset_left)
    have hk := hi.mono_set (show C \ V ⊆ C from sdiff_subset)
    have hf : μ (C ∩ V) < ⊤ := (measure_mono inter_subset_left).trans_lt hμ
    have hw := norm_setIntegral_le_of_norm_le_const (f := fun x => g p - g x) hf
      (C := e) (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hg _ hpB _ (hCB hx.1) (by rw [dist_comm]; exact hx.2))
    rw [integral_sub (integrableOn_const hf.ne) hj, setIntegral_const, smul_eq_mul,
      Real.norm_eq_abs] at hw
    have hun : (∫ x in C ∩ V, g x ∂μ) + (∫ x in C \ V, g x ∂μ) = ∫ x in C, g x ∂μ := by
      rw [← setIntegral_union (by exact disjoint_left.mpr fun _ h h' => h'.2 h.2) (hC.diff hm) hj hk,
        inter_union_sdiff]
    rw [Sample.cons_sum, ← hun, add_sub_add_comm, ← measureReal_inter_add_sdiff hm hμ.ne, mul_add]
    exact (abs_add_le _ _).trans (add_le_add hw (hs g e hk he' hg))

theorem quadrature (hB : B ⊆ Metric.ball 0 1) (hc : IsCompact B) (hη : 0 < η) :
    ∃ N, ∃ S : Sample n N, AccurateOn (angular n) B η S := by
  obtain ⟨D,hd,hf,hh⟩ := hc.finite_cover_balls hη
  exact rule_aux _ hB hd hf B hc.measurableSet (Subset.rfl) (angular_finite hc) hh

end Transverse
end Drum
end
