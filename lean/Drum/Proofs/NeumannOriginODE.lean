-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Neumann

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Matrix
noncomputable section
namespace Drum
open Classical

namespace Neumann
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {b : ℝ} {L : ℝ → Mat m} {X Y : ℝ → ℝ → Mat m}

/-! Global parameter dependence for a continuous linear system.
The Picard map acts on all continuous paths. A common iterate is a
contraction on any compact parameter interval.

The factorial estimate follows `ODE.FunSpace.dist_iterate_next_apply_le`
in Mathlib/Analysis/ODE/PicardLindelof.lean (Yury Kudryashov and Winston Yin,
copyright 2021 Yury Kudryashov, Apache 2.0). Here the space of curves has
no a priori bound on the velocity or on the excursion from the initial value. -/

namespace OriginODE
open Function intervalIntegral
open scoped Nat NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (hb : 0 < b) (A : ℝ → ℝ → E →L[ℝ] E)
  (hA : Continuous (uncurry A)) (x : E)

def rhs (z : ℝ) (u : C(Icc (0 : ℝ) b, E)) (s : ℝ) : E :=
  A z s (u (projIcc 0 b hb.le s))

omit [CompleteSpace E] in
include hA in
theorem rhs_cont (z : ℝ) (u : C(Icc (0 : ℝ) b, E)) :
    Continuous (rhs hb A z u) :=
  (hA.comp (continuous_const.prodMk continuous_id)).clm_apply
    (u.continuous.comp continuous_projIcc)

def step (z : ℝ) (u : C(Icc (0 : ℝ) b, E)) : C(Icc (0 : ℝ) b, E) :=
  ⟨fun t => x + ∫ s in (0 : ℝ)..t.val, rhs hb A z u s,
    continuous_const.add ((continuous_primitive
      (rhs_cont hb A hA z u).intervalIntegrable 0).comp continuous_subtypeVal)⟩

omit [CompleteSpace E] in
theorem step_apply (z : ℝ) (u : C(Icc (0 : ℝ) b, E)) (t : Icc (0 : ℝ) b) :
    step hb A hA x z u t = x + ∫ s in (0 : ℝ)..t.val, rhs hb A z u s := rfl

omit [CompleteSpace E] in
theorem step_cont (u : ℝ → C(Icc (0 : ℝ) b, E)) (hu : Continuous u) :
    Continuous (fun z => step hb A hA x z (u z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (uncurry fun z => rhs hb A z (u z)) :=
    hA.clm_apply ((hu.comp continuous_fst).eval
      (continuous_projIcc.comp continuous_snd))
  exact continuous_const.add ((continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hc).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

omit [CompleteSpace E] in
theorem iterate_estimate (z : ℝ) (K : ℝ≥0)
    (hK : ∀ t ∈ Icc (0 : ℝ) b, ‖A z t‖ ≤ K)
    (u v : C(Icc (0 : ℝ) b, E)) (n : ℕ) (t : Icc (0 : ℝ) b) :
    dist ((step hb A hA x z)^[n] u t) ((step hb A hA x z)^[n] v t) ≤
      (K * |t.val - 0|) ^ n / n ! * dist u v := by
  induction n generalizing t with
  | zero => simpa using (ContinuousMap.dist_apply_le_dist (f := u) (g := v) t)
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm, step_apply, step_apply,
      add_sub_add_left_eq_sub, ← integral_sub
        ((rhs_cont hb A hA z _).intervalIntegrable _ _)
        ((rhs_cont hb A hA z _).intervalIntegrable _ _)]
    calc
      _ ≤ ∫ s in uIoc 0 t.val, K ^ (n + 1) * |s - 0| ^ n / n ! * dist u v := by
        rw [norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        apply ae_restrict_mem measurableSet_Ioc |>.mono
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) b :=
          subset_trans uIoc_subset_uIcc (uIcc_subset_Icc ⟨le_rfl, hb.le⟩ t.property) hs
        unfold rhs
        rw [← map_sub, projIcc_of_mem _ hs']
        refine ((A z s).le_opNorm _).trans ?_
        rw [← dist_eq_norm]
        refine (mul_le_mul (hK s hs') (ih ⟨s, hs'⟩) dist_nonneg (by positivity)).trans ?_
        simp only [pow_succ', mul_pow, mul_div_assoc, mul_assoc]
        exact le_rfl
      _ ≤ _ := by
        apply le_of_abs_le
        rw [← abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          abs_mul, abs_div, abs_mul, abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc,
          abs_div, abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div,
          ← abs_mul, ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]

omit [CompleteSpace E] in
theorem local_contraction (z₀ : ℝ) :
    ∃ (n : ℕ) (c : ℝ≥0), ∀ᶠ z in 𝓝 z₀, ContractingWith c (step hb A hA x z)^[n] := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc (0 : ℝ) b)).exists_bound_of_continuousOn
      hA.continuousOn
  let K := M.toNNReal
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * b)
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have hpos : 0 ≤ ((K : ℝ) * b) ^ n / n ! := by positivity
  refine ⟨n, ⟨_, hpos⟩, ?_⟩
  filter_upwards [Icc_mem_nhds (show z₀ - 1 < z₀ by linarith)
    (show z₀ < z₀ + 1 by linarith)] with z hz
  have hK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : ‖A z t‖ ≤ K :=
    (hM (z,t) ⟨hz, ht⟩).trans (Real.le_coe_toNNReal _)
  refine ⟨hn, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  change _ ≤ ((K : ℝ) * b) ^ n / n ! * dist u v
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  refine (iterate_estimate hb A hA x z K hK u v n t).trans ?_
  rw [sub_zero, abs_of_nonneg t.property.1]
  have ht := t.property.1
  gcongr
  exact t.property.2

theorem fixed_family :
    ∃ u : ℝ → C(Icc (0 : ℝ) b, E), Continuous u ∧
      ∀ z, IsFixedPt (step hb A hA x z) (u z) := by
  have he (z : ℝ) : ∃ v, IsFixedPt (step hb A hA x z) v := by
    obtain ⟨n, c, hc⟩ := local_contraction hb A hA x z
    exact ⟨_, hc.self_of_nhds.isFixedPt_fixedPoint_iterate⟩
  choose u hu using he
  refine ⟨u, continuous_iff_continuousAt.mpr fun z₀ => ?_, hu⟩
  obtain ⟨n, c, hc⟩ := local_contraction hb A hA x z₀
  have hi (k : ℕ) : Continuous fun z => (step hb A hA x z)^[k] (u z₀) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp only [iterate_succ_apply']
      exact step_cont hb A hA x _ ih
  have hd : Tendsto (fun z => dist (u z₀) ((step hb A hA x z)^[n] (u z₀)) /
      (1 - (c : ℝ))) (𝓝 z₀) (𝓝 0) := by
    have h := ((continuous_const.dist (hi n)).div_const (1 - (c : ℝ))
      (f := fun z => dist (u z₀) ((step hb A hA x z)^[n] (u z₀)))).continuousAt
      (x := z₀)
    simpa only [ContinuousAt, ((hu z₀).iterate n).eq, dist_self, zero_div] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [hc] with z hz
  rw [dist_comm]
  exact hz.dist_le_of_fixedPoint _ ((hu z).iterate n)

include hb hA in
/-- Extend the integrand before integrating, to keep ordinary two-sided
derivatives even at the endpoints. -/
theorem solve :
    ∃ f : ℝ → ℝ → E, Continuous (uncurry f) ∧ ∀ z, f z 0 = x ∧
      ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt (f z) (A z t (f z t)) t := by
  obtain ⟨u, hu, he⟩ := fixed_family hb A hA x
  let f := fun z t => x + ∫ s in (0 : ℝ)..t, rhs hb A z (u z) s
  have hc : Continuous (uncurry fun z => rhs hb A z (u z)) :=
    hA.clm_apply ((hu.comp continuous_fst).eval (continuous_projIcc.comp continuous_snd))
  refine ⟨f, continuous_const.add (continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hc), fun z => ⟨by simp [f], ?_⟩⟩
  intro t ht
  have h := rhs_cont hb A hA z (u z)
  have hd : HasDerivAt (f z) (rhs hb A z (u z) t) t :=
    (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add x
  have heq : u z ⟨t, ht⟩ = f z t := congrArg (fun v : C(Icc (0 : ℝ) b, E) => v ⟨t, ht⟩)
    (he z).eq.symm
  unfold rhs at hd
  rwa [projIcc_of_mem _ ht, heq] at hd

end OriginODE

/-- Matrix multiplication, continuous in the elementwise norm. -/
def originMul : Mat m →L[ℝ] Mat m →L[ℝ] Mat m :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mul ℝ (Mat m))).toContinuousLinearMap

private def system (A : Mat m) : (Mat m × Mat m) →L[ℝ] (Mat m × Mat m) :=
  (ContinuousLinearMap.snd ℝ (Mat m) (Mat m)).prod
    (-((originMul A).comp (ContinuousLinearMap.fst ℝ (Mat m) (Mat m))))

private theorem system_cont : Continuous (system (m := m)) := by
  apply continuous_clm_apply.mpr
  intro p
  change Continuous (fun A : Mat m => (p.2, -(originMul A p.1)))
  exact continuous_const.prodMk ((originMul.continuous.clm_apply continuous_const).neg)

/-- Solutions from arbitrary initial matrices, with joint continuity. -/
theorem origin_pair (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b)) (P Q : Mat m) :
    ∃ X Y : ℝ → ℝ → Mat m,
      Continuous (fun zt : ℝ × ℝ => X zt.1 zt.2) ∧
      Continuous (fun zt : ℝ × ℝ => Y zt.1 zt.2) ∧
      ∀ z, X z 0 = P ∧ Y z 0 = Q ∧ ∀ t ∈ Icc (0 : ℝ) b,
        HasDerivAt (X z) (Y z t) t ∧
        HasDerivAt (Y z) (-((L t + z • (1 : Mat m)) * X z t)) t := by
  let A := fun (z t : ℝ) => system (L (projIcc 0 b hb.le t) + z • (1 : Mat m))
  have hc : Continuous (Function.uncurry A) :=
    system_cont.comp (((continuousOn_iff_continuous_domRestrict.mp hL).comp
      (continuous_projIcc.comp continuous_snd)).add (continuous_fst.smul continuous_const))
  obtain ⟨f, hf, he⟩ := OriginODE.solve hb A hc (P,Q)
  refine ⟨fun z t => (f z t).1, fun z t => (f z t).2, hf.fst, hf.snd,
    fun z => ⟨congrArg Prod.fst (he z).1, congrArg Prod.snd (he z).1, ?_⟩⟩
  intro t ht
  have hd := (he z).2 t ht
  simp only [A, projIcc_of_mem _ ht] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ (Mat m) (Mat m)).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ (Mat m) (Mat m)).hasFDerivAt.comp_hasDerivAt t hd⟩

/-- Fundamental Neumann solutions. Both endpoint derivatives are two-sided. -/
theorem exists_evolves (hb : 0 < b) (hL : ContinuousOn L (Icc 0 b)) :
    ∃ X Y : ℝ → ℝ → Mat m, Phase.Evolves L b X Y ∧
      ContinuousOn (fun zt : ℝ × ℝ => X zt.1 zt.2) (univ ×ˢ Icc 0 b) ∧
      ContinuousOn (fun zt : ℝ × ℝ => Y zt.1 zt.2) (univ ×ˢ Icc 0 b) := by
  obtain ⟨X, Y, hx, hy, he⟩ := origin_pair hb hL 1 0
  exact ⟨X, Y, he, hx.continuousOn, hy.continuousOn⟩

end Neumann
end Drum
end
