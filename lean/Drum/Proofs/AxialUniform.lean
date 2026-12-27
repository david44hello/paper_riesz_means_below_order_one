-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialModel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

section Uniform

variable {X : Type} [MetricSpace X] [LocallyCompactSpace X] {K : Set X} {a b h : ℝ}

def cellEval (F : X → ℝ → ℝ → ℝ) (x : X) (a h : ℝ) (i : ℕ) :=
  h * F x (tick a h i) (tick a h (i+1))

theorem mesh_bound {n : ℕ} (hh : 0 < h) (hb : tick a h n = b)
    (F : X → ℝ → ℝ → ℝ) (x : X)
    (hc : Continuous (fun t => F x t t)) (ε : ℝ)
    (he : ∀ (i : Fin n), ∀ t ∈ Icc (tick a h i) (tick a h (i.val + 1)),
       F x (tick a h i) (tick a h (i.val+1)) ≤ F x t t + ε) :
    (∑ i : Fin n, cellEval F x a h i) ≤ (∫ t in a..b, F x t t) + (b-a)*ε := by
  let f := fun t => F x t t + ε
  have hf : Continuous f := hc.add continuous_const
  calc
    _ ≤ ∑ i : Fin n, ∫ t in (tick a h i)..(tick a h (i.val+1)), f t := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hlt := (sub_pos.mp (show 0 < tick a h (i.val+1) - tick a h i by
        rw [tick_step]; exact hh)).le
      have hmi := intervalIntegral.integral_mono_on (μ := volume) hlt intervalIntegrable_const
        (hf.intervalIntegrable _ _) (he i)
      rw [intervalIntegral.integral_const,tick_step,smul_eq_mul] at hmi
      exact hmi
    _ = ∫ t in a..b, f t := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in (tick a h k)..(tick a h (k+1)), f t),
        intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _),hb]
      simp [tick]
    _ = _ := by
      unfold f
      rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const,smul_eq_mul]

theorem tick_pair {n : ℕ} (hh : 0 < h) (hb : tick a h n = b)
    (i : Fin n) : a ≤ tick a h i ∧ tick a h (i.val+1) ≤ b := by
  constructor
  · unfold tick; exact le_add_of_nonneg_right (by positivity)
  · rw [← hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt) hh.le)

/-- Uniformity in a compact parameter gives a single mesh for every
direction in the finite-dimensional trial space. -/
theorem fine_mesh (hK : IsCompact K) (hne : K.Nonempty) (hab : a < b)
    (F : X → ℝ → ℝ → ℝ) (hf : Continuous (fun p : X × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hs : ∀ x ∈ K, (∫ t in a..b, F x t t) < 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (h : ℝ), 0 < h ∧ h < r ∧ tick a h n = b ∧
      ∀ x ∈ K, (∑ i : Fin n, cellEval F x a h i) < 0 := by
  let A := fun x => ∫ t in a..b, F x t t
  have ha : Continuous A := by
    unfold A
    simp_rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    exact hf.comp (show Continuous (fun p : X × ℝ => (p.1,p.2,p.2)) by fun_prop)
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn hne ha.continuousOn
  let ε := -A y / (2*(b-a))
  have hp := sub_pos.mpr hab
  have hy' : A y < 0 := hs _ hy
  have he : 0 < ε := div_pos (neg_pos.mpr hy') (by positivity)
  have hk := hK.prod (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc a b ×ˢ Icc a b))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  have hd := lt_min hr hδ
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/min r δ)
  have hn' := (div_pos hp hd).trans hn
  let h := (b-a)/n
  have hh : 0 < h := div_pos hp hn'
  have hsmall : h < min r δ := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn)
  have hend : tick a h n = b := by unfold tick h; field_simp; ring
  refine ⟨n,h,hh,lt_of_lt_of_le hsmall (min_le_left _ _),hend,fun x hx => ?_⟩
  have hc : Continuous (fun t => F x t t) :=
    hf.comp (show Continuous (fun t : ℝ => (x,t,t)) by fun_prop)
  refine lt_of_le_of_lt (mesh_bound hh hend F x hc ε ?_) ?_
  · intro i t ht
    obtain ⟨hl,hr'⟩ := tick_pair hh hend i
    have ht' : t ∈ Icc a b := ⟨hl.trans ht.1,ht.2.trans hr'⟩
    have ht0 : tick a h i ∈ Icc a b := ⟨hl,ht.1.trans ht'.2⟩
    have ht1 : tick a h (i.val+1) ∈ Icc a b := ⟨ht'.1.trans ht.2,hr'⟩
    have hs' := hu (x,tick a h i,tick a h (i.val+1)) ⟨hx,ht0,ht1⟩
      (x,t,t) ⟨hx,ht',ht'⟩ (by
        simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff,abs_lt]
        have hh' := hsmall.trans_le (min_le_right r δ)
        exact ⟨hδ,⟨by linarith [tick_step a h i,ht.2], by linarith [ht.1]⟩,
          ⟨by linarith [ht.2],by linarith [tick_step a h i,ht.1]⟩⟩)
    rw [Real.dist_eq,abs_lt] at hs'
    exact (sub_lt_iff_lt_add'.mp hs'.2).le
  · have heq : (b-a)*ε = -A y / 2 := by unfold ε; field_simp
    change A x + _ < _
    rw [heq]; linarith [show A x ≤ A y from hmax hx]

end Uniform

end Axial
end Drum
end
