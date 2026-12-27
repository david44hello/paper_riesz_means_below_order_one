-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsBasis

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

def slopeF (U : Set (Euc d)) (E : ℝ) : ℝ :=
  countGap U E / H U E - beta d / E

theorem riesz_continuous (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) :
    ContinuousAt (riesz U 1) E := by
  let s := (finite_count hd hU (E+1)).toFinset
  have h : Continuous (fun t : ℝ => ∑ k ∈ s, (max (t-dirichletEig0 U k) 0) ^ (1:ℝ)) := by
    simp only [Real.rpow_one]
    fun_prop
  apply h.continuousAt.congr
  filter_upwards [gt_mem_nhds (show E < E+1 by linarith)] with t ht
  exact (sum_at hd hU zero_lt_one (le_of_lt ht)).symm

theorem riesz_right (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) :
    HasDerivWithinAt (riesz U 1) (dirichletCount U E) (Ici E) E := by
  let s := (finite_count hd hU E).toFinset
  have hcard : s.card = dirichletCount U E := by
    rw [dirichletCount, ite_eq_right (U_ne hU), Set.ncard_eq_toFinset_card _ (finite_count hd hU E)]
  let b := dirichletEig U (dirichletCount U E + 1)
  have hlt : E < b := (dirichletCount_lt_iff_lt_eig (by omega : 1 ≤ d) hU
    (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  let g := fun t : ℝ => (dirichletCount U E : ℝ) * t - ∑ k ∈ s, dirichletEig0 U k
  have eq (t : ℝ) (ht : E ≤ t) (htb : t < b) : riesz U 1 t = g t := by
    have hle : dirichletCount U t ≤ dirichletCount U E :=
      Nat.le_of_lt_succ ((dirichletCount_lt_iff_lt_eig (by omega : 1 ≤ d) hU
        (Nat.succ_pos _)).mpr htb)
    have he : (finite_count hd hU t).toFinset = s := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro k hk
        simp only [s, Set.Finite.mem_toFinset, mem_ofPred_eq] at hk ⊢
        exact hk.trans ht
      · rw [hcard]
        simpa [dirichletCount, U_ne hU, Set.ncard_eq_toFinset_card _ (finite_count hd hU t)] using hle
    rw [sum_at hd hU zero_lt_one (le_refl t), he]
    calc
      _ = ∑ k ∈ s, (t-dirichletEig0 U k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : dirichletEig0 U k ≤ E := by simpa [s] using hk
        rw [Real.rpow_one, max_eq_left (sub_nonneg.mpr (hk'.trans ht))]
      _ = g t := by simp [Finset.sum_sub_distrib, g, hcard]
  have hg : HasDerivAt g (dirichletCount U E) E := by
    simpa [g] using ((hasDerivAt_id' E).const_mul (dirichletCount U E : ℝ)).sub_const
      (∑ k ∈ s, dirichletEig0 U k)
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (eq E le_rfl hlt)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with t ht htb
  exact eq t ht htb

theorem F_cont (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) : ContinuousAt (F U) E := by
  have h : ContinuousAt (H U) E := by
    have hg : ContinuousAt (fun t : ℝ => weylConst 1 d * t ^ (nu d + 1) * vol U) E :=
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hE.ne'))).mul continuousAt_const
    exact hg.sub (riesz_continuous hd hU E)
  exact (h.log (H_pos heat hd hU hE).ne').sub
    (continuousAt_const.mul (continuousAt_id.log hE.ne'))

theorem F_right (heat : HeatComparison) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) : HasDerivWithinAt (F U) (slopeF U E) (Ici E) E := by
  have hg : HasDerivAt (fun t => factor d 1 t * vol U) (index U E) E := by
    have hnu := nu_pos hd
    have hg := (((hasDerivAt_id' E).rpow_const (p := nu d + 1)
      (Or.inl hE.ne')).const_mul (weylConst 1 d)).mul_const (vol U)
    unfold factor index
    convert hg using 1
    rw [wc_one, add_sub_cancel_right]
    field_simp
  have hh : HasDerivWithinAt (H U) (countGap U E) (Ici E) E :=
    hg.hasDerivWithinAt.sub (riesz_right hd hU E)
  have hlog := ((hasDerivAt_id' E).log hE.ne').const_mul (beta d)
  unfold F slopeF
  simpa only [mul_one_div] using!
    (hh.log (H_pos heat hd hU hE).ne').sub hlog.hasDerivWithinAt

theorem count_upper (cb : StrictCountBound) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) :
    countGap U E ≤ 32 * weylConst 0 d * E ^ nu d * loss U (scale d E) := by
  have h := cb (by omega : 1 ≤ d) hU (Real.sqrt_pos.mpr hE)
  have he : (Real.sqrt E) ^ d = E ^ nu d := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hE.le,
      show (1:ℝ)/2 * d = nu d by unfold nu; ring]
  rw [time_def d hE, Real.sq_sqrt hE.le, he] at h
  have hs : strictCount U E ≤ dirichletCount U E := by
    simp only [strictCount, dirichletCount, ite_eq_right (U_ne hU)]
    exact Set.ncard_le_ncard (fun j (hj : dirichletEig0 U j < E) => hj.le) (finite_count hd hU E)
  exact le_trans (sub_le_sub le_rfl (Nat.cast_le.mpr hs)) h

theorem slope_upper (heat : HeatComparison) (cb : StrictCountBound)
    (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    slopeF U E ≤ 64 * nu d / E := by
  have hν := nu_one hd
  have hn := nu_pos hd
  have hp := H_pos heat hd hU hE
  have hl := mul_le_mul_of_nonneg_left (heat_lower heat hd hU hE) (fac_pos d zero_le_one hE).le
  rw [← H_def U hE, fac_one hE] at hl
  have hc := count_upper cb hd hU hE
  have hb : 0 ≤ beta d / E := by unfold beta; positivity
  refine (sub_le_self _ hb).trans ((div_le_iff₀ hp).mpr ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hE]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < nu d + 1)] at hl
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hE.le
    _ ≤ 32 * (H U E * (nu d + 1)) := by linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hν hp.le]

/-- Take the first point in the closure of a strict superlevel set. This
retains a nonnegative right derivative, even at eigenvalue energies. -/
theorem first_crossing (f : ℝ → ℝ) {a b z : ℝ} (hab : a ≤ b)
    (hc : ∀ x ∈ Icc a b, ContinuousAt f x)
    (ha : f a < z) (hb : z < f b) :
    ∃ x ∈ Icc a b, f x = z ∧ (∀ t ∈ Icc a x, f t ≤ z) ∧
      ∀ D : ℝ, HasDerivWithinAt f D (Ici x) x → 0 ≤ D := by
  let S := {x : ℝ | x ∈ Icc a b ∧ z < f x}
  have hs : closure S ⊆ Icc a b := closure_minimal (fun _ hy => hy.1) isClosed_Icc
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.of_isClosed_subset isClosed_closure hs).exists_isLeast
    ⟨b,subset_closure (show b ∈ S from ⟨⟨hab,le_rfl⟩,hb⟩)⟩
  have ix := hs hx
  have hf := mem_closure_iff_frequently.mp hx
  have hg : z ≤ f x := by
    by_contra! hn
    obtain ⟨t,ht,ht'⟩ := (hf.and_eventually ((hc x ix).eventually (gt_mem_nhds hn))).exists
    exact lt_asymm ht.2 ht'
  have hax : a < x := ix.1.lt_of_ne (by rintro rfl; exact ha.not_ge hg)
  have hle : f x ≤ z := by
    by_contra! hn
    have he : ∀ᶠ t in 𝓝[<] x, a < t ∧ z < f t :=
      ((lt_mem_nhds hax).and ((hc x ix).eventually (lt_mem_nhds hn))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,⟨hat,hzt⟩,htx⟩ := (he.and self_mem_nhdsWithin).exists
    exact (not_le_of_gt htx) (hmin (subset_closure (show t ∈ S from
      ⟨⟨hat.le,(le_of_lt htx).trans ix.2⟩,hzt⟩)))
  refine ⟨x,ix,le_antisymm hle hg,?_,?_⟩
  · rintro t ⟨hat,htx⟩
    by_contra! ht
    have hxt := hmin (subset_closure (show t ∈ S from ⟨⟨hat,htx.trans ix.2⟩,ht⟩))
    exact ht.not_ge ((le_antisymm htx hxt) ▸ hle)
  · intro D hD
    by_contra! hn
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hD
    have hneg := hlim.eventually (gt_mem_nhds hn)
    rw [eventually_nhdsWithin_iff] at hneg
    obtain ⟨t,ht,ht'⟩ := (hf.and_eventually hneg).exists
    have hxt : x < t := (hmin (subset_closure ht)).lt_of_ne (by
      intro h; rw [h] at hle; exact ht.2.not_ge hle)
    have hsl : slope f x t < 0 := ht' ⟨hxt.le, hxt.ne'⟩
    rw [slope_def_field] at hsl
    exact (div_pos (sub_pos.mpr (hle.trans_lt ht.2)) (sub_pos.mpr hxt)).not_ge hsl.le

end Records
end Drum
end
