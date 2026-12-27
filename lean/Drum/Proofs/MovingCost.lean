-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingCut

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Integrating the cutoff comparison and taking infima on the core. -/
variable {v w : Euc d → ℝ} {U O V K : Set (Euc d)} {C D t : ℝ}

theorem grad_integrable (hv : v ∈ testFunctions O) : Integrable (gradSq v) := by
  apply integrable_finsetSum
  intro i _
  let e : Euc d := EuclideanSpace.single i 1
  have h : Continuous (pd i v) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hv.1.continuous_fderiv (by simp))
  have hc : HasCompactSupport (pd i v) :=
    (hv.2.1.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L e) (by simp)
  exact (show Continuous (fun x => (pd i v x)^2) from h.pow 2).integrable_of_hasCompactSupport
    (hc.comp_left (g := fun x : ℝ => x^2) (by simp))

theorem sq_integrable (hv : v ∈ testFunctions O) : Integrable (fun x => (v x)^2) :=
  (show Continuous (fun x => (v x)^2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hv.2.1.comp_left (g := fun x : ℝ => x^2) (by simp))

theorem error_integrable (hv : v ∈ testFunctions O) (hf : volume U < ⊤) :
    IntegrableOn (fun x => (1-v x)^2) U := by
  have h : Integrable v := hv.1.continuous.integrable_of_hasCompactSupport hv.2.1
  have hc : IntegrableOn (fun _ : Euc d => (1:ℝ)) U := integrableOn_const hf.ne
  simp_rw [sub_sq,one_pow,mul_one]
  exact (hc.sub (h.integrableOn.const_mul _)).add (sq_integrable hv).integrableOn

theorem mass_compare (hv : v ∈ testFunctions O) (hO : IsOpen O) (hf : volume O < ⊤)
    (hU : IsFiniteVolOpen U) :
    (∫ x in U, (1 - v x)^2) ≤ (∫ x in O, (1 - v x)^2) + vol (U \ O) := by
  let f (x : Euc d) := (1 - v x)^2
  have hi : IntegrableOn f (U ∩ O) := (error_integrable hv hf).mono_set inter_subset_right
  have hj : IntegrableOn f (U \ O) := (error_integrable hv hU.2.2).mono_set sdiff_subset
  have he : U = (U ∩ O) ∪ (U \ O) := by ext; simp
  have hpart : (∫ x in U, f x) = (∫ x in U ∩ O, f x) + (∫ x in U \ O, f x) := by
    conv_lhs => rw [he]
    exact setIntegral_union (by rw [Set.disjoint_left]; exact fun _ h h' => h'.2 h.2)
      (hU.1.measurableSet.diff hO.measurableSet) hi hj
  have hzero : (∫ x in U \ O, f x) = vol (U \ O) := by
    have h0 : EqOn f (fun _ => 1) (U \ O) := by
      intro x hx
      have hv0 := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport v from fun h => hx.2 (hv.2.2 h))
      simp [f,hv0]
    rw [setIntegral_congr_fun (hU.1.measurableSet.diff hO.measurableSet) h0]
    simp [vol,Measure.real]
  rw [hzero] at hpart
  refine hpart.le.trans (add_le_add ?_ le_rfl)
  exact setIntegral_mono_set (error_integrable hv hf)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hx.2)

theorem cut_cost (hv : v ∈ testFunctions O) (hw : w ∈ testFunctions Set.univ)
    (ho : IsOpen V) (hs : O \ U ⊆ V) (h : ∀ x ∈ V, 1 ≤ w x)
    (hO : IsOpen O) (hf : volume O < ⊤) (hU : IsFiniteVolOpen U)
    (hc : ∀ y, |clip y| ≤ C) (hd : ∀ y, |deriv guardBump y| ≤ D)
    (hd' : 2 ≤ D) (ht : 0 < t) :
    loss U 1 ≤ (1+t) * (cost O 1 v + vol (U \ O)) +
      ((1+t⁻¹)*(C*D)^2) * (mass w + energy w) := by
  let M := (1+t⁻¹)*(C*D)^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hp := prune_test hv hw ho hs h
  have he : energy (prune v w) ≤ (1+t)*energy v + M*energy w := by
    have H := integral_mono (grad_integrable hp)
      (((grad_integrable hv).const_mul (1+t)).add ((grad_integrable hw).const_mul M))
      (fun x => prune_gradient hv hw hc hd x ht)
    rw [integral_add' ((grad_integrable hv).const_mul (1+t)) ((grad_integrable hw).const_mul M),
      integral_const_mul, integral_const_mul] at H
    exact H
  have hm : (∫ x in U, (1 - prune v w x)^2) ≤
      (1+t) * ((∫ x in O, (1-v x)^2) + vol (U \ O)) + M * mass w := by
    have hi := (error_integrable hv hU.2.2).const_mul (1+t)
    have hj := (sq_integrable hw).integrableOn (s := U) |>.const_mul M
    have H := integral_mono (error_integrable hp hU.2.2) (hi.add hj)
      (fun x => prune_mass hc hd' x ht)
    rw [integral_add' hi hj, integral_const_mul, integral_const_mul] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_compare hv hO hf hU) (by positivity))
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral (sq_integrable hw)
        (Eventually.of_forall fun _ => sq_nonneg _)) hM))
  refine (loss_le_cost zero_le_one hp).trans ?_
  unfold cost
  change _ ≤ _ + M * _
  linarith only [hm,he]

theorem loss_cut (hO : IsOpen O) (hf : volume O < ⊤) (hU : IsFiniteVolOpen U)
    (hk : IsCompact K) (hs : O \ U ⊆ K)
    (hc : ∀ y, |clip y| ≤ C) (hd : ∀ y, |deriv guardBump y| ≤ D)
    (hd' : 2 ≤ D) (hc' : 0 < C) (ht : 0 < t) :
    loss U 1 ≤ (1+t) * (loss O 1 + vol (U \ O)) + ((1+t⁻¹)*(C*D)^2) * cap 1 K := by
  have ht' : 0 < 1+t := by positivity
  have hd0 : 0 < D := by linarith
  have hM : 0 < ((1+t⁻¹)*(C*D)^2) := by positivity
  rw [← sub_le_iff_le_add, ← div_le_iff₀' ht', ← sub_le_iff_le_add]
  refine le_loss fun v hv => ?_
  rw [sub_le_iff_le_add, div_le_iff₀' ht', sub_le_iff_le_add,
    ← sub_le_iff_le_add', ← div_le_iff₀' hM]
  apply le_cap hk
  intro w hw V ho hv' h
  rw [div_le_iff₀' hM, sub_le_iff_le_add']
  exact cut_cost hv hw ho (hs.trans hv') h hO hf hU hc hd hd' ht

theorem loss_cut_bound {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ, ∀ O U K : Set (Euc d), IsOpen O → volume O < ⊤ → IsFiniteVolOpen U →
      IsCompact K → O \ U ⊆ K →
      loss U 1 ≤ (1+t) * (loss O 1 + vol (U \ O)) + M * cap 1 K := by
  obtain ⟨C,hc,hc'⟩ := clip_bound
  obtain ⟨D,hd⟩ := guardBump.hasCompactSupport.deriv.exists_bound_of_continuous
    ((guardBump.contDiff (n := 1)).continuous_deriv le_rfl)
  refine ⟨(1+t⁻¹)*(C*max 2 D)^2, ?_⟩
  intro O U K hO hf hU hk hs
  exact loss_cut hO hf hU hk hs hc' (fun y => (show |deriv guardBump y| ≤ D from hd y).trans
    (le_max_right _ _)) (le_max_left _ _) hc ht

end Moving
end Drum
end
