-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksRecords
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}


variable {E : ℝ}

/-- An upper set of the open energy interval agrees almost everywhere with
a terminal interval. This includes the degenerate empty case. -/
theorem upper_set_integral {h : ℝ → ℝ} {s : Set ℝ} (hs : s ⊆ Set.Ioo 0 E)
    (hup : ∀ u ∈ s, ∀ v ∈ Set.Ioo 0 E, u ≤ v → v ∈ s)
    (ht : ∀ u ∈ Set.Icc 0 E, 0 ≤ ∫ x in Set.Ioo u E, h x) :
    0 ≤ ∫ x in s, h x := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  have h0 : (0 : ℝ) ∈ lowerBounds s := fun _ hx => (hs hx).1.le
  have hb : BddBelow s := ⟨0,h0⟩
  let a := sInf s
  have ha : 0 ≤ a := le_csInf hne h0
  obtain ⟨x,hx⟩ := hne
  have haE : a < E := (csInf_le hb hx).trans_lt (hs hx).2
  have heq : s =ᵐ[volume] Set.Ioo a E := by
    have hne : ∀ᵐ y : ℝ, y ≠ a := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with y hy
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne (csInf_le hb h) (Ne.symm hy), (hs h).2⟩
    intro h
    obtain ⟨z,hz,hyz⟩ := exists_lt_of_csInf_lt ⟨x,hx⟩ h.1
    exact hup z hz y ⟨ha.trans_lt h.1,h.2⟩ hyz.le
  rw [setIntegral_congr_set heq]
  exact ht a ⟨ha,haE.le⟩

/-- Tail inequalities pass to increasing nonnegative weights, including
unbounded weights at the endpoint. Fubini is justified using |w h|. -/
theorem weight_tails {h w : ℝ → ℝ} (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hm : MonotoneOn w (Set.Ioo 0 E))
    (hi : IntegrableOn (fun x => w x * h x) (Set.Ioo 0 E))
    (ht : ∀ u ∈ Set.Icc 0 E, 0 ≤ ∫ x in Set.Ioo u E, h x) :
    0 ≤ ∫ x in Set.Ioo 0 E, w x * h x := by
  let A := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ w p.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hw.comp measurable_fst))
  let F := fun x z : ℝ => (Set.Ioc 0 (w x)).indicator (fun _ => h x) z
  have hF : Measurable (Function.uncurry F) := by
    exact (hh.comp measurable_fst).indicator hA
  have slice (x : ℝ) : (∫ z, F x z) = w x * h x := by
    unfold F
    rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc,sub_zero,
      max_eq_left (hw0 x),smul_eq_mul]
  have hnorm (x : ℝ) : (∫ z, ‖F x z‖) = ‖w x * h x‖ := by
    have h1 : (fun z => ‖F x z‖) = (Set.Ioc 0 (w x)).indicator (fun _ => ‖h x‖) := by
      ext z
      by_cases hz : z ∈ Set.Ioc 0 (w x) <;> simp [F,hz]
    rw [h1,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc,sub_zero,
      max_eq_left (hw0 x),smul_eq_mul,norm_mul,Real.norm_eq_abs (w x),abs_of_nonneg (hw0 x)]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioo 0 E)).prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      change Integrable ((Set.Ioc 0 (w x)).indicator (fun _ => h x))
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const
    · change Integrable (fun x => ∫ z, ‖F x z‖) _
      simp_rw [hnorm]
      exact hi.norm
  simp_rw [← slice]
  rw [integral_integral_swap hint]
  apply integral_nonneg
  intro z
  let s := {x : ℝ | 0 < z ∧ z ≤ w x}
  have hs : MeasurableSet s := by
    by_cases hz : 0 < z
    · simp only [s,hz,true_and]
      exact measurableSet_le measurable_const hw
    simp [s,hz]
  have heq : (fun x => F x z) = s.indicator h := by
    ext x
    by_cases hh' : 0 < z ∧ z ≤ w x
    · simp [F,s,hh'.1,hh'.2]
    simp [F,s,show z ∉ Set.Ioc 0 (w x) from hh',hh']
  change 0 ≤ ∫ x in Set.Ioo 0 E, F x z
  rw [heq,setIntegral_indicator hs]
  apply upper_set_integral Set.inter_subset_left _ ht
  intro u hu v hv huv
  exact ⟨hv,hu.2.1,hu.2.2.trans (hm hu.1 hv huv)⟩


variable {σ : ℝ}

def weight (σ E x : ℝ) := σ * max (E - x) 0 ^ (σ - 1)

theorem weight_measurable (σ E : ℝ) : Measurable (weight σ E) := by
  unfold weight
  fun_prop

theorem weight_nonneg (hσ : 0 < σ) (E x : ℝ) : 0 ≤ weight σ E x :=
  mul_nonneg hσ.le (Real.rpow_nonneg (le_max_right _ _) _)

theorem weight_mono (hσ : 0 < σ) (hs : σ ≤ 1) (E : ℝ) :
    MonotoneOn (weight σ E) (Set.Ioo 0 E) := by
  intro x _ y hy hxy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    ((sub_pos.mpr hy.2).trans_le (le_max_left _ _))
    (max_le_max (sub_le_sub_left hxy E) le_rfl) (sub_nonpos.mpr hs)) hσ.le

theorem weight_int (hσ : 0 < σ) (hE : 0 < E) :
    IntervalIntegrable (weight σ E) volume 0 E := by
  have h := ((intervalIntegral.intervalIntegrable_rpow' (a := E) (b := 0)
    (show -1 < σ - 1 by linarith)).comp_sub_left E).const_mul σ
  rw [sub_self,sub_zero] at h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le] at h ⊢
  apply h.congr_fun _ measurableSet_Ioo
  intro x hx
  simp [weight,max_eq_left (sub_nonneg.mpr hx.2.le)]

theorem weight_mass {a : ℝ} (hσ : 0 < σ) (ha : a ≤ E) :
    (∫ x in Set.Ioo a E, weight σ E x) = (E - a) ^ σ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := E)
    (fun y => y ^ (σ - 1)) E
  rw [sub_self,
    integral_rpow (.inl (by linarith : -1 < σ - 1)), sub_add_cancel,
    Real.zero_rpow hσ.ne',sub_zero] at h
  calc
    _ = ∫ x in a..E, σ * (E - x) ^ (σ - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ha] at hx
      simp [weight,max_eq_left (sub_nonneg.mpr hx.2)]
    _ = _ := by rw [intervalIntegral.integral_const_mul,h]; field_simp

theorem weight_beta {a : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ x in Set.Ioo 0 E, weight σ E x * x ^ a) =
    E ^ (a + σ) * Real.Gamma (1 + σ) * Real.Gamma (1 + a) / Real.Gamma (1 + σ + a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hE.le]
  let g := fun x : ℝ => weight σ E x * x ^ a
  let f := fun x => g (E - x)
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := E) g E
  rw [sub_self, sub_zero] at hsub
  have hscale := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f hE.ne'
  rw [mul_zero,mul_one,smul_eq_mul] at hscale
  have heq : (∫ x in (0 : ℝ)..1, f (E * x)) =
      σ * E ^ (σ - 1) * E ^ a * (Real.Gamma σ * Real.Gamma (1 + a) /
        Real.Gamma (σ + (1 + a))) := by
    rw [← beta_real hσ ha, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    dsimp only [g,f,weight]
    rw [sub_sub_cancel, max_eq_left (mul_nonneg hE.le hx.1),
      show E - E * x = E * (1 - x) by ring, Real.mul_rpow hE.le hx.1,
      Real.mul_rpow hE.le (sub_nonneg.mpr hx.2)]
    ring
  change (∫ x in (0 : ℝ)..E, g x) = _
  rw [← hsub]
  change (∫ x in (0 : ℝ)..E, f x) = _
  apply mul_left_cancel₀ (inv_ne_zero hE.ne')
  rw [← hscale,heq, Real.rpow_sub hE,Real.rpow_one,
    Real.rpow_add hE, add_comm 1 σ,Real.Gamma_add_one hσ.ne',
    show σ + (1 + a) = σ + 1 + a by ring]
  field_simp


theorem model_int (hσ : 0 < σ) (hE : 0 < E) (d : ℕ) (c : ℝ) :
    IntegrableOn (fun x => weight σ E x * (c * x ^ ((d : ℝ) / 2))) (Set.Ioo 0 E) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le]
  exact (weight_int hσ hE).mul_continuousOn
    (continuous_const.mul (Real.continuous_rpow_const (by positivity))).continuousOn

theorem model_identity {m : ℕ} (hm : 1 ≤ m) (hσ : 0 < σ) (hE : 0 < E) (c : ℝ) :
    (∫ x in Set.Ioo 0 E, weight σ E x * (weylConst 0 m * c * x ^ ((m : ℝ) / 2))) =
      c * denom m σ E := by
  have h : (0 : ℝ) < m / 2 := by positivity
  simp_rw [mul_left_comm (weight σ E _) (weylConst 0 m * c)]
  rw [integral_const_mul,weight_beta h hσ hE]
  unfold denom weylConst
  rw [add_zero, Real.Gamma_one]
  field_simp



theorem count_mono (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    Monotone (dirichletCount U) := by
  intro x y hxy
  have h := riesz_mono hd hU (σ := 0) le_rfl hxy
  simpa [riesz] using h

theorem eig_count (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) (j : ℕ) :
    dirichletEig0 U j ≤ E ↔ j < dirichletCount U E := by
  simpa [dirichletEig,Nat.succ_le_iff] using
    (le_dirichletCount_iff_eig_le (E := E) (by omega : 1 ≤ d) hU
      (Nat.succ_pos j : 1 ≤ j.succ)).symm

theorem count_domain (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {S : Set (Euc d)} (hS : IsFiniteVolOpen S) (hsub : U ⊆ S) (E : ℝ) :
    dirichletCount U E ≤ dirichletCount S E := by
  have hne : U.Nonempty := by
    by_contra! h
    simpa [h] using hU.2.1
  by_contra! h
  have h1 := (dirichletEig0_anti_domain (by omega) hU.1 hne hsub _).trans
    ((eig_count hd hU E _).mpr h)
  exact (lt_irrefl _) ((eig_count hd hS E _).mp h1)

def count (U : Set (Euc d)) (x : ℝ) : ℝ := dirichletCount U x

theorem count_meas (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) :
    Measurable (count U) :=
  Monotone.measurable (fun _ _ h => Nat.cast_le.mpr (count_mono hd hU h))

theorem count_sum (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) (w : ℝ → ℝ) :
    Set.EqOn (fun x => w x * count U x)
      (fun x => ∑ j ∈ Finset.range (dirichletCount U E),
        (Set.Ici (dirichletEig0 U j)).indicator w x) (Set.Ioo 0 E) := by
  intro x hx
  have h := count_mono hd hU hx.2.le
  have hs : (Finset.range (dirichletCount U E)).filter (fun j => dirichletEig0 U j ≤ x) =
      Finset.range (dirichletCount U x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, eig_count hd hU]
    exact ⟨And.right, fun hj => ⟨hj.trans_le h,hj⟩⟩
  simp only [Set.indicator, Set.mem_Ici, ← Finset.sum_filter, hs, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, count, mul_comm]

theorem step_integral (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (haE : a ≤ E) :
    (∫ x in Set.Ioo 0 E, (Set.Ici a).indicator (weight σ E) x) =
      max (E - a) 0 ^ σ := by
  have heq : Set.Ico (0 : ℝ) E ∩ Set.Ici a = Set.Ico a E := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨ha.trans h.1,h.2⟩,h.1⟩⟩
  rw [← integral_Ico_eq_integral_Ioo,setIntegral_indicator measurableSet_Ici,heq,
    integral_Ico_eq_integral_Ioo,weight_mass hσ haE,max_eq_left (sub_nonneg.mpr haE)]

theorem count_int (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (hE : 0 < E) :
    IntegrableOn (fun x => weight σ E x * count U x) (Set.Ioo 0 E) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le).mp (weight_int hσ hE)
  apply IntegrableOn.congr_fun _ (count_sum hd hU E (weight σ E)).symm measurableSet_Ioo
  exact integrable_finsetSum _ fun j _ => h.indicator measurableSet_Ici

theorem count_identity (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ x in Set.Ioo 0 E, weight σ E x * count U x) = riesz U σ E := by
  have hne : U ≠ ∅ := fun h => by simpa [h] using hU.2.1
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le).mp (weight_int hσ hE)
  rw [setIntegral_congr_fun measurableSet_Ioo (count_sum hd hU E (weight σ E)),
    integral_finsetSum,riesz,ite_eq_right hσ.ne',rieszMean,ite_eq_right hne,
    tsum_eq_sum (s := Finset.range (dirichletCount U E))]
  · exact Finset.sum_congr rfl fun j hj => step_integral hσ (dirichletEig0_nonneg U j)
      ((eig_count hd hU E j).mpr (Finset.mem_range.mp hj))
  · intro j hj
    have he := lt_of_not_ge (mt (eig_count hd hU E j).mp (mt Finset.mem_range.mpr hj))
    rw [max_eq_right (sub_nonpos.mpr he.le), Real.zero_rpow hσ.ne']
  exact fun j _ => h.indicator measurableSet_Ici

end LocalRanks


end Drum
end
