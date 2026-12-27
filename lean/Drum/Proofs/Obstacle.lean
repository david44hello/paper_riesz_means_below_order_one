-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Mathlib

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {S U K : Set (Euc d)}

def obstacleWeight (p b x : ℝ) : ℝ := p * (b - x) ^ (p - 1)

/-- The classical Riesz layer integral, needed only from orders zero and one.
The normalization in the second case is the elementary beta integral. -/
def ObstacleLayers (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ r p b : ℝ, (r = 0 ∨ r = 1) → 0 < p → 0 < b →
    IntegrableOn (fun x => (r * p + 1) * obstacleWeight p b x * F r x) (Ioc 0 b) ∧
    (∫ x in Ioc 0 b, (r * p + 1) * obstacleWeight p b x * F r x) = F (p + r) b

private theorem a51Gap (hd : 1 ≤ d) (hS : IsFiniteVolOpen S)
    (hU : IsOpen U) (hsub : U ⊆ S)
    (hl : ∀ Y : Set (Euc d), IsOpen Y → volume Y < ⊤ → ObstacleLayers (riesz Y)) :
    ObstacleLayers (fun r x => riesz S r x - riesz U r x) ∧
      ∀ x : ℝ, 0 ≤ riesz S 0 x - riesz U 0 x := by
  have hfin := (measure_mono hsub).trans_lt hS.2.2
  constructor
  · intro r p b hr hp hb
    obtain ⟨hi, he⟩ := hl S hS.1 hS.2.2 r p b hr hp hb
    obtain ⟨hj, hf⟩ := hl U hU hfin r p b hr hp hb
    simp only [mul_sub]
    exact ⟨hi.sub hj, by rw [integral_sub hi hj, he, hf]⟩
  · intro x
    simp only [riesz, ite_true, sub_nonneg, Nat.cast_le]
    rcases U.eq_empty_or_nonempty with hem | hne
    · simp [hem, dirichletCount]
    have hV : IsFiniteVolOpen U := ⟨hU, hU.measure_pos volume hne, hfin⟩
    by_cases hz : dirichletCount U x = 0
    · simp [hz]
    have hn : 1 ≤ dirichletCount U x := Nat.one_le_iff_ne_zero.mpr hz
    apply (le_dirichletCount_iff_eig_le hd hS hn).mpr
    exact (dirichletEig0_anti_domain hd hU hne hsub _).trans
      ((le_dirichletCount_iff_eig_le hd hV hn).mp le_rfl)

private theorem a51Moment {p a : ℝ} (hp : 0 < p) (ha : a < 1) :
    IntegrableOn (obstacleWeight p 1) (Ioc a 1) ∧
    (∫ x in Ioc a 1, obstacleWeight p 1 x) = (1 - a) ^ p := by
  have he : (∫ x in Ioc a 1, obstacleWeight p 1 x) = (1 - a) ^ p := by
    rw [← intervalIntegral.integral_of_le ha.le]
    unfold obstacleWeight
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) 1,
      sub_self, integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    field_simp
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  exact (Real.rpow_pos_of_pos (sub_pos.mpr ha) p).ne' he.symm

private theorem a51Split {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Ioc 0 1)) (ha : 0 ≤ a) (hb : a ≤ 1) :
    IntegrableOn f (Ioc 0 a) ∧ IntegrableOn f (Ioc a 1) ∧
    (∫ x in Ioc 0 1, f x) = (∫ x in Ioc 0 a, f x) + ∫ x in Ioc a 1, f x := by
  have h₁ := hf.mono_set (Ioc_subset_Ioc le_rfl hb)
  have h₂ := hf.mono_set (Ioc_subset_Ioc ha le_rfl)
  refine ⟨h₁, h₂, ?_⟩
  have hd : Disjoint (Ioc (0 : ℝ) a) (Ioc a 1) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
  rw [← Ioc_union_Ioc_eq_Ioc ha hb, setIntegral_union hd measurableSet_Ioc h₁ h₂]

variable {F : ℝ → ℝ → ℝ} {σ : ℝ}

private theorem a51First (h : ObstacleLayers F) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (F 0) (Ioc 0 b) ∧ (∫ x in Ioc 0 b, F 0 x) = F 1 b := by
  simpa [obstacleWeight] using h 0 1 b (Or.inl rfl) zero_lt_one hb

private theorem a51Weighted (h : ObstacleLayers F) (hs : 0 < σ) :
    IntegrableOn (fun x => obstacleWeight σ 1 x * F 0 x) (Ioc 0 1) ∧
    (∫ x in Ioc 0 1, obstacleWeight σ 1 x * F 0 x) = F σ 1 := by
  simpa using h 0 σ 1 (Or.inl rfl) hs zero_lt_one

private theorem a51LowerWeight (h : ObstacleLayers F) (hn : ∀ x, 0 ≤ F 0 x)
    (hs : 0 < σ) :
    σ * (2 : ℝ) ^ (-max (σ - 1) 0) * F 1 (1 / 2) ≤ F σ 1 := by
  obtain ⟨hi, he⟩ := a51First h (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨hw, hw'⟩ := a51Weighted h hs
  obtain ⟨hl, _, hsplit⟩ := a51Split hw
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [← hw', hsplit, ← he, ← integral_const_mul]
  apply le_add_of_le_of_nonneg
  · refine integral_mono_ae (hi.const_mul _) hl ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply mul_le_mul_of_nonneg_right _ (hn x)
    unfold obstacleWeight
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    exact (Real.rpow_le_rpow (by norm_num) (by linarith [hx.2])
      (le_max_right (σ - 1) 0)).trans
        (Real.rpow_le_rpow_of_exponent_ge (by linarith [hx.2])
          (by linarith [hx.1]) (le_max_left _ _))
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (mul_nonneg hs.le (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)) (hn x)

/-- Mixing the first means gives a uniform bound even as the order tends to infinity. -/
private theorem a51Large (h : ObstacleLayers F) {B : ℝ}
    (hj : ∀ t : ℝ, 0 < t → t ≤ 1 → F 1 t ≤ B * t)
    (hs : 1 ≤ σ) : F σ 1 ≤ B := by
  rcases hs.eq_or_lt with he | hs
  · subst σ
    simpa using hj 1 zero_lt_one le_rfl
  have hp : 0 < σ - 1 := sub_pos.mpr hs
  have hs0 : 0 < σ := zero_lt_one.trans hs
  obtain ⟨hi, he⟩ := h 1 (σ - 1) 1 (Or.inr rfl) hp zero_lt_one
  simp only [one_mul, sub_add_cancel] at hi he
  obtain ⟨hu, eu⟩ := a51Moment hp zero_lt_one
  obtain ⟨hv, ev⟩ := a51Moment hs0 zero_lt_one
  have hb : F σ 1 ≤ ∫ x in Ioc (0 : ℝ) 1,
      B * (σ * obstacleWeight (σ - 1) 1 x - (σ - 1) * obstacleWeight σ 1 x) := by
    rw [← he]
    refine integral_mono_ae hi (((hu.const_mul σ).sub (hv.const_mul (σ - 1))).const_mul B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 := sub_nonneg.mpr hx.2
    have hpow : (1 - x) ^ (σ - 1 - 1) * (1 - x) = (1 - x) ^ (σ - 1) := by
      rcases hx.2.eq_or_lt with hxe | hxl
      · rw [hxe, sub_self, mul_zero, Real.zero_rpow hp.ne']
      · simpa using (Real.rpow_add (sub_pos.mpr hxl) (σ - 1 - 1) 1).symm
    have hid : σ * obstacleWeight (σ - 1) 1 x * x =
        σ * obstacleWeight (σ - 1) 1 x - (σ - 1) * obstacleWeight σ 1 x := by
      unfold obstacleWeight
      rw [← hpow]
      ring
    have hw : 0 ≤ σ * obstacleWeight (σ - 1) 1 x :=
      mul_nonneg hs0.le (mul_nonneg hp.le (Real.rpow_nonneg hx0 _))
    refine (mul_le_mul_of_nonneg_left (hj x hx.1 hx.2) hw).trans ?_
    rw [← hid]
    exact le_of_eq (by ring)
  rw [integral_const_mul, integral_sub (hu.const_mul σ) (hv.const_mul (σ - 1)),
    integral_const_mul, integral_const_mul, eu, ev] at hb
  simpa using hb

/-- The split can be taken at C/M when the count bound holds down to zero. -/
private theorem a51Small (h : ObstacleLayers F) (hn : ∀ x, 0 ≤ F 0 x)
    {A C M : ℝ} (hc : 0 ≤ C) (hcm : C ≤ M)
    (hj : F 1 1 ≤ A * C) (hm : ∀ x : ℝ, 0 < x → x ≤ 1 → F 0 x ≤ A * M)
    (hs : 0 < σ) (hs' : σ < 1) :
    F σ 1 ≤ 2 * A * C ^ σ * M ^ (1 - σ) := by
  obtain ⟨hi, ei⟩ := a51First h zero_lt_one
  obtain ⟨hw, ew⟩ := a51Weighted h hs
  rcases hc.eq_or_lt with hz | hc
  · subst C
    have hz : (∫ x in Ioc (0 : ℝ) 1, F 0 x) = 0 :=
      le_antisymm (by rw [ei]; simpa using hj) (integral_nonneg hn)
    have hae : F 0 =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi).mp hz
    have hwz : (fun x => obstacleWeight σ 1 x * F 0 x)
        =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hae] with x hx
      change F 0 x = 0 at hx
      simp [hx]
    rw [← ew, integral_congr_ae hwz]
    simp [Real.zero_rpow hs.ne']
  have hM := hc.trans_le hcm
  let q := C / M
  have hq : 0 < q := div_pos hc hM
  have hq1 : q ≤ 1 := (div_le_iff₀ hM).mpr (by simpa using hcm)
  have ha := sub_nonneg.mpr hq1
  have hb := sub_lt_self (1 : ℝ) hq
  obtain ⟨hil, _, esi⟩ := a51Split hi ha hb.le
  obtain ⟨hwl, hwr, esw⟩ := a51Split hw ha hb.le
  obtain ⟨ht, et⟩ := a51Moment hs hb
  have hleft : (∫ x in Ioc 0 (1 - q), obstacleWeight σ 1 x * F 0 x) ≤
      q ^ (σ - 1) * (A * C) := by
    have hmass : (∫ x in Ioc 0 (1 - q), F 0 x) ≤ A * C := by
      rw [← ei, esi] at hj
      exact (le_add_of_nonneg_right (integral_nonneg hn)).trans hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hq.le _))
    rw [← integral_const_mul]
    refine integral_mono_ae hwl (hil.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply mul_le_mul_of_nonneg_right _ (hn x)
    unfold obstacleWeight
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [hx.2]) _) hs'.le).trans
      (Real.rpow_le_rpow_of_nonpos hq (by linarith [hx.2]) (by linarith))
  have hright : (∫ x in Ioc (1 - q) 1, obstacleWeight σ 1 x * F 0 x) ≤
      q ^ σ * (A * M) := by
    rw [sub_sub_cancel] at et
    rw [← et, ← integral_mul_const]
    refine integral_mono_ae hwr (ht.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_le_mul_of_nonneg_left (hm x (ha.trans_lt hx.1) hx.2)
      (mul_nonneg hs.le (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))
  have hqM : q * M = C := div_mul_cancel₀ _ hM.ne'
  have hpow : q ^ (σ - 1) * q = q ^ σ := by
    simpa using (Real.rpow_add hq (σ - 1) 1).symm
  have hbal : q ^ (σ - 1) * (A * C) = q ^ σ * (A * M) := by
    rw [← hpow, ← hqM]
    ring
  have hid : M * q ^ σ = C ^ σ * M ^ (1 - σ) := by
    unfold q
    rw [Real.div_rpow hc.le hM.le, Real.rpow_sub hM, Real.rpow_one]
    ring
  rw [← ew, esw]
  refine (add_le_add hleft hright).trans (le_of_eq ?_)
  rw [hbal]
  linear_combination 2 * A * hid

private theorem a51Finite (I : Finset ℕ) (f : ℕ → ℝ) :
    HasSum (fun j => if j ∈ I then f j else 0) (∑ j ∈ I, f j) := by
  let g := fun j => if j ∈ I then f j else 0
  have hg : HasSum g (∑ j ∈ I, g j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
  have he : (∑ j ∈ I, g j) = ∑ j ∈ I, f j :=
    Finset.sum_congr rfl fun _ hj => if_pos hj
  rw [he] at hg
  exact hg

/-- Our analytic inputs for the lower bound. The heat inequalities are the
cut half-space comparison and free diagonal estimate at the chosen time.
The remaining inputs are the form trace, Parseval, projection symmetry,
and compact smooth approximation of the norm of the error vector.
The approximation uses a positive perturbation on the compact set. -/
def ObstacleFrame (S U K : Set (Euc d)) (τ r : ℝ) : Prop :=
  ∃ (v w : ℕ → Euc d → ℝ) (I : Finset ℕ) (E : ℝ),
    let l := dirichletEig0 S
    let P := fun j => ∑ i ∈ Finset.range (strictCount U (1 / 2)), l2Inner (v j) (w i) • w i
    let G := fun j => ∑ i ∈ I, l2Inner (v j) (v i - P i) ^ 2
    (∀ j, j ∈ I ↔ l j ≤ 1 / 4) ∧
    (∀ x ∈ K, ∃ a b : ℝ,
      HasSum (fun j => Real.exp (-τ * l j) * v j x ^ 2) a ∧
      HasSum (fun j => Real.exp (-τ * l j / 2) * v j x ^ 2) b ∧
      2 * r ^ 2 ≤ a ∧ Real.exp (-τ / 8) * b ≤ r ^ 2) ∧
    (∀ j, mass (v j - P j) + mass (P j) = 1) ∧
    HasSum (fun j => (1 / 2 - l j) * mass (P j)) (riesz U 1 (1 / 2)) ∧
    (∀ j, HasSum (fun i => l2Inner (v i) (P j) ^ 2) (mass (P j))) ∧
    (∀ j, 1 / 2 < l j → ∀ i ∈ I,
      l2Inner (v j) (v i - P i) = -l2Inner (v i) (P j)) ∧
    HasSum G (∑ i ∈ I, mass (v i - P i)) ∧
    HasSum (fun j => (1 + l j) * G j) E ∧
    ∀ ε : ℝ, 0 < ε → ∃ f ∈ testFunctions (Set.univ : Set (Euc d)),
      (∀ x ∈ K, 0 ≤ f x ∧ (∑ i ∈ I, v i x ^ 2) < f x ^ 2) ∧
      mass f + energy f ≤ E + ε

private theorem a51Mass (f : Euc d → ℝ) : 0 ≤ mass f :=
  integral_nonneg fun _ => sq_nonneg _

private theorem a51CapNonneg (K : Set (Euc d)) : 0 ≤ cap 1 K := by
  apply Real.sInf_nonneg
  rintro _ ⟨f, _, _, rfl⟩
  exact add_nonneg (a51Mass f) (mul_nonneg (sq_nonneg _) (energy_nonneg f))

private theorem a51Projection (hd : 1 ≤ d) (hS : IsFiniteVolOpen S)
    {τ r : ℝ} (ht : 0 < τ) (hr : 0 < r) (hf : ObstacleFrame S U K τ r) :
    r ^ 2 * cap 1 K ≤ 6 * (riesz S 1 (1 / 2) - riesz U 1 (1 / 2)) := by
  obtain ⟨v, w, I, E, hI, heat, ho, hP, hpar, hsym, hG, hE, hcore⟩ := hf
  let l := dirichletEig0 S
  let P := fun j => ∑ i ∈ Finset.range (strictCount U (1 / 2)), l2Inner (v j) (w i) • w i
  let G := fun j => ∑ i ∈ I, l2Inner (v j) (v i - P i) ^ 2
  let L := fun j => mass (v j - P j)
  have hlow : ∀ x ∈ K, r ^ 2 ≤ ∑ i ∈ I, v i x ^ 2 := by
    intro x hx
    obtain ⟨a, b, ha, hb, h₁, h₂⟩ := heat x hx
    have h : a ≤ (∑ i ∈ I, v i x ^ 2) + Real.exp (-τ / 8) * b := by
      refine hasSum_le ?_ ha ((a51Finite I (fun i => v i x ^ 2)).add
        (hb.mul_left (Real.exp (-τ / 8))))
      intro j
      by_cases hj : j ∈ I
      · rw [if_pos hj]
        apply le_add_of_le_of_nonneg
        · apply mul_le_of_le_one_left (sq_nonneg _)
          rw [← Real.exp_zero, Real.exp_le_exp]
          nlinarith [dirichletEig0_nonneg S j]
        · positivity
      · rw [if_neg hj, zero_add, ← mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [Real.exp_le_exp]
        have hl := lt_of_not_ge (mt (hI j).mpr hj)
        nlinarith
    linarith
  have hcap : r ^ 2 * cap 1 K ≤ E := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, htest, hK, hcost⟩ := hcore ε hε
    have hlt : ∀ x ∈ K, r < f x := by
      intro x hx
      nlinarith [(hK x hx).1, (hK x hx).2, hlow x hx]
    have hc : cap 1 K ≤ mass (r⁻¹ • f) + (1 : ℝ) ^ 2 * energy (r⁻¹ • f) := by
      refine csInf_le ⟨0, ?_⟩ ?_
      · rintro _ ⟨g, _, _, rfl⟩
        exact add_nonneg (a51Mass g) (mul_nonneg (sq_nonneg _) (energy_nonneg g))
      · refine ⟨_, (testFunctions univ).smul_mem r⁻¹ htest,
          ⟨{x | r < f x}, isOpen_lt continuous_const htest.1.continuous,
            fun x hx => hlt x hx, ?_⟩, rfl⟩
        intro x hx
        change 1 ≤ r⁻¹ * f x
        rw [← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
        exact le_of_lt hx
    have hm : mass (r⁻¹ • f) = (r⁻¹) ^ 2 * mass f := by
      simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
    rw [hm, energy_mul htest] at hc
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg r)).trans (le_trans ?_ hcost)
    apply le_of_eq
    field_simp <;> ring
  have hSsum : HasSum (fun j => max (1 / 2 - l j) 0) (riesz S 1 (1 / 2)) := by
    have hne : S ≠ ∅ := by
      intro he
      have h := hS.2.1
      simp [he] at h
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp
      (dirichletEig0_tendsto_atTop hd hS) (1 / 2)).exists_forall_of_atTop
    let q := fun j => max (1 / 2 - l j) 0
    have hq : HasSum q (∑ j ∈ Finset.range n, q j) := by
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      exact max_eq_right (sub_nonpos.mpr (hn j (not_lt.mp (mt Finset.mem_range.mpr hj))))
    simpa [riesz, rieszMean, hne, q, l] using hq.summable.hasSum
  have hbound : E + 3 / 2 * (∑ i ∈ I, L i) ≤
      3 / 2 * (∑ i ∈ I, L i) + 6 * (riesz S 1 (1 / 2) - riesz U 1 (1 / 2)) := by
    refine hasSum_le ?_ (hE.add ((a51Finite I L).mul_left (3 / 2)))
      ((hG.mul_left (3 / 2)).add ((hSsum.sub hP).mul_left 6))
    intro j
    change (1 + l j) * G j + 3 / 2 * (if j ∈ I then L j else 0) ≤
      3 / 2 * G j + 6 * (max (1 / 2 - l j) 0 - (1 / 2 - l j) * mass (P j))
    have hg : 0 ≤ G j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm : 0 ≤ L j := a51Mass _
    rcases le_or_gt (l j) (1 / 2) with hj | hj
    · have he : mass (P j) = 1 - L j := by
        have hh : L j + mass (P j) = 1 := ho j
        linarith
      rw [max_eq_left (sub_nonneg.mpr hj), he]
      have hg' := mul_nonneg (sub_nonneg.mpr hj) hg
      by_cases hi : j ∈ I
      · rw [if_pos hi]
        have hl : l j ≤ 1 / 4 := (hI j).mp hi
        nlinarith only [hg', mul_nonneg (sub_nonneg.mpr hl) hm]
      · rw [if_neg hi]
        nlinarith only [hg', mul_nonneg (sub_nonneg.mpr hj) hm]
    · have hi : j ∉ I := fun h => by
        have hl : l j ≤ 1 / 4 := (hI j).mp h
        linarith
      have hb : G j ≤ mass (P j) := by
        calc
          _ = ∑ i ∈ I, l2Inner (v i) (P j) ^ 2 :=
            Finset.sum_congr rfl fun i h => by rw [hsym j hj i h, neg_sq]
          _ ≤ _ := ((hpar j).summable.sum_le_tsum I
            (fun _ _ => sq_nonneg _)).trans_eq (hpar j).tsum_eq
      rw [if_neg hi, max_eq_right (sub_nonpos.mpr hj.le)]
      nlinarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hj.le),
        mul_nonneg (sub_nonneg.mpr hj.le) (a51Mass (P j))]
  exact hcap.trans (by linarith only [hbound])

/-- Our cutoff trial input. The multiplier is max(1-u²,0), whose squared
gradient is bounded by 4|∇u|². The last inequality is the form trial
inequality before estimating either of the two local spectral densities. -/
def ObstacleTrials (d : ℕ) (B : ℝ) : Prop :=
  ∀ S K : Set (Euc d), IsFiniteVolOpen S → IsCompact K → K ⊆ S →
    ∀ u ∈ testFunctions (Set.univ : Set (Euc d)),
    (∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ u x) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ v : ℕ → Euc d → ℝ,
      let I := Finset.range (strictCount S t)
      let N := fun x => ∑ j ∈ I, v j x ^ 2
      let R := fun x => ∑ j ∈ I, (t - dirichletEig0 S j) * v j x ^ 2
      let g := fun x => max (1 - u x ^ 2) 0 ^ 2 * R x - 4 * gradSq u x * N x
      Integrable R ∧ riesz S 1 t = ∫ x, R x ∧
      (∀ x, 0 ≤ R x ∧ R x ≤ N x ∧ N x ≤ B * t) ∧
      Integrable g ∧ (∫ x, g x) ≤ riesz (S \ K) 1 t

private theorem a51TrialBound {B : ℝ} (hB : 0 < B) (htr : ObstacleTrials d B)
    (hS : IsFiniteVolOpen S) (hK : IsCompact K) (hsub : K ⊆ S)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    riesz S 1 t - riesz (S \ K) 1 t ≤ 4 * B * cap 1 K * t := by
  rw [mul_right_comm (4 * B), mul_comm (4 * B * t),
    ← div_le_iff₀ (show 0 < 4 * B * t by positivity)]
  apply le_csInf
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Euc d)
    let b : ContDiffBump (0 : Euc d) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
    refine ⟨_, b, ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩,
      ⟨Metric.ball 0 (|r| + 1), Metric.isOpen_ball, ?_, ?_⟩, rfl⟩
    · intro x hx
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp (hr hx))
        (by linarith [le_abs_self r])
    · intro x hx
      exact (b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)).ge
  · rintro _ ⟨u, hu, ho, rfl⟩
    rw [div_le_iff₀ (show 0 < 4 * B * t by positivity)]
    obtain ⟨v, hr, he, hd, hg, hb⟩ := htr S K hS hK hsub u hu ho t ht ht'
    let I := Finset.range (strictCount S t)
    let N := fun x => ∑ j ∈ I, v j x ^ 2
    let R := fun x => ∑ j ∈ I, (t - dirichletEig0 S j) * v j x ^ 2
    let g := fun x => max (1 - u x ^ 2) 0 ^ 2 * R x - 4 * gradSq u x * N x
    have hi : Integrable (fun x => u x ^ 2) :=
      (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).integrable_of_hasCompactSupport
        (hu.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
    have hj : Integrable (gradSq u) := by
      unfold gradSq
      apply integrable_finsetSum
      intro i _
      have hc : Continuous (pd i u) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
          (hu.1.continuous_fderiv (by simp))
      exact (show Continuous (fun x => pd i u x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
        ((hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)).comp_left
          (g := fun z : ℝ => z ^ 2) (by norm_num))
    calc
      _ ≤ ∫ x, R x - g x := by
        rw [integral_sub hr hg, he]
        exact sub_le_sub_left hb _
      _ ≤ ∫ x, 4 * B * t * (u x ^ 2 + gradSq u x) := by
        refine integral_mono (hr.sub hg) ((hi.add hj).const_mul _) fun x => ?_
        have hx : 0 ≤ R x ∧ R x ≤ N x ∧ N x ≤ B * t := hd x
        have hw : 1 - max (1 - u x ^ 2) 0 ^ 2 ≤ 4 * u x ^ 2 := by
          nlinarith [le_max_left (1 - u x ^ 2) 0,
            sq_nonneg (max (1 - u x ^ 2) 0 - 1), sq_nonneg (u x)]
        have h₁ := mul_le_mul hw (hx.2.1.trans hx.2.2) hx.1 (by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hx.2.2
          (show 0 ≤ gradSq u x from Finset.sum_nonneg fun _ _ => sq_nonneg _)
        change R x - g x ≤ _
        unfold g
        linarith only [h₁, h₂]
      _ = _ := by
        rw [integral_const_mul, integral_add hi hj]
        unfold mass energy
        ring

/-- Our earlier count and first-mean comparisons at energy t, in volume
units multiplied by the count Weyl constant and t^(d/2). Variational
scaling absorbs the factor 1/t for d ≥ 2. The empty domain has zero sums. -/
def ObstacleCounts (d : ℕ) (a B : ℝ) : Prop :=
  ∀ Y : Set (Euc d), IsOpen Y → volume Y < ⊤ → ∀ t : ℝ, 0 < t → t ≤ 1 →
    let V := weylConst 0 d * t ^ ((d : ℝ) / 2) * vol Y
    (-B) * loss Y 1 ≤ V - riesz Y 0 t ∧
    V - riesz Y 0 t ≤ 32 * (V - a * riesz Y 1 t / t) ∧
    V - a * riesz Y 1 t / t ≤ B * loss Y 1

/-- Proposition A5.1, conditional on the displayed analytic inputs.
The count comparison eliminates the need for a separate resolvent trial on U. -/
theorem obstacle_proof
    (layers : ∀ d : ℕ, 2 ≤ d → ∀ Y : Set (Euc d), IsOpen Y →
      volume Y < ⊤ → ObstacleLayers (riesz Y))
    (frames : ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ →
      ∃ L τ r : ℝ, 1 < L ∧ 0 < τ ∧ 0 < r ∧
      ∀ S U K : Set (Euc d), IsFiniteVolOpen S → IsOpen U → U ⊆ S →
        IsCompact K → K ⊆ S \ U → TruncatedHalfSpace S K L δ → ObstacleFrame S U K τ r)
    (upper : ∀ d : ℕ, 2 ≤ d → ∃ B : ℝ, 0 < B ∧ ObstacleTrials d B ∧
      ObstacleCounts d (weylConst 0 d / weylConst 1 d) B) :
    Obstacle := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  constructor
  · intro δ hδ
    obtain ⟨L, τ, r, hL, ht, hr, hf⟩ := frames d hd δ hδ
    refine ⟨L, r ^ 2 / 6, hL, by positivity, ?_⟩
    intro S U K hS hU hsub hK hKU hball σ hs
    obtain ⟨hl, hn⟩ := a51Gap hd1 hS hU hsub (layers d hd)
    have hp := a51Projection hd1 hS ht hr (hf S U K hS hU hsub hK hKU hball)
    have hj : r ^ 2 / 6 * cap 1 K ≤ riesz S 1 (1 / 2) - riesz U 1 (1 / 2) := by
      linarith only [hp]
    unfold obstacleCost
    refine le_trans ?_ (a51LowerWeight hl hn hs)
    rw [show r ^ 2 / 6 * σ * (2 : ℝ) ^ (-max (σ - 1) 0) * cap 1 K =
      σ * (2 : ℝ) ^ (-max (σ - 1) 0) * (r ^ 2 / 6 * cap 1 K) by ring]
    exact mul_le_mul_of_nonneg_left hj (by positivity)
  · obtain ⟨B, hB, htr, hcounts⟩ := upper d hd
    let a := weylConst 0 d / weylConst 1 d
    have ha : 0 < a := div_pos (weylConst_pos le_rfl d) (weylConst_pos zero_le_one d)
    let A := 33 * B + 32 * (a * (4 * B))
    have hA : 0 < A := by unfold A; positivity
    have hAB : 4 * B ≤ A := by
      unfold A
      linarith [show 0 < 32 * (a * (4 * B)) by positivity]
    refine ⟨2 * A, by positivity, ?_⟩
    intro S K hS hK hsub σ hs
    let U := S \ K
    have hU : IsOpen U := hS.1.sdiff hK.isClosed
    have hu : U ⊆ S := sdiff_subset
    have hfin := (measure_mono hu).trans_lt hS.2.2
    obtain ⟨hl, hn⟩ := a51Gap hd1 hS hU hu (layers d hd)
    have hc := a51CapNonneg K
    have hD := loss_nonneg S zero_le_one
    have hj : ∀ t : ℝ, 0 < t → t ≤ 1 →
        riesz S 1 t - riesz U 1 t ≤ 4 * B * cap 1 K * t :=
      a51TrialBound hB htr hS hK hsub
    have hm : ∀ t : ℝ, 0 < t → t ≤ 1 →
        riesz S 0 t - riesz U 0 t ≤ A * (loss S 1 + cap 1 K) := by
      intro t ht ht'
      have hcounts' : ObstacleCounts d a B := hcounts
      obtain ⟨hs0, _, hs1⟩ := hcounts' S hS.1 hS.2.2 t ht ht'
      obtain ⟨_, hu0, _⟩ := hcounts' U hU hfin t ht ht'
      have hv : vol U ≤ vol S := ENNReal.toReal_mono hS.2.2.ne (measure_mono hu)
      have hv' := mul_le_mul_of_nonneg_left hv
        (mul_nonneg (weylConst_pos le_rfl d).le
          (Real.rpow_nonneg ht.le ((d : ℝ) / 2)))
      have hdif : a * riesz S 1 t / t - a * riesz U 1 t / t ≤ a * (4 * B * cap 1 K) := by
        rw [← sub_div, ← mul_sub, div_le_iff₀ ht, mul_assoc a (4 * B * cap 1 K) t]
        exact mul_le_mul_of_nonneg_left (hj t ht ht') ha.le
      unfold A
      linarith only [hs0, hs1, hu0, hv', hdif, mul_nonneg hB.le hc,
        mul_nonneg (show 0 ≤ a * (4 * B) by positivity) hD]
    constructor
    · intro hs'
      refine (a51Large hl hj hs').trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hAB, hA]) hc
    · intro hs'
      have hj1 : riesz S 1 1 - riesz U 1 1 ≤ A * cap 1 K := by
        have h := hj 1 zero_lt_one le_rfl
        rw [mul_one] at h
        exact h.trans (mul_le_mul_of_nonneg_right hAB hc)
      exact a51Small hl hn hc (le_add_of_nonneg_left hD) hj1 hm hs hs'

end Drum
end
