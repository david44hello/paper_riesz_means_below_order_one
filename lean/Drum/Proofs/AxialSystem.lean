-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialMultiplier
public import Drum.Proofs.AxialEnergy
public import Drum.Proofs.AxialMask
public import Drum.Proofs.AxialSpectrum

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

theorem test_lift (d : ℕ) : ∃ L : (Euc d → ℝ) →ₗ[ℝ] RealSpace d,
    ∀ g (hg : compactTest g), L g = inj g hg := by
  let J : testFunctions (Set.univ : Set (Euc d)) →ₗ[ℝ] RealSpace d := {
    toFun := fun g => inj g.val g.property
    map_add' := fun g h => by
      apply Subtype.ext
      change (inj _ (g+h).property : CSpace d) =
        (inj g.val g.property : CSpace d) + (inj h.val h.property : CSpace d)
      apply Lp.ext
      filter_upwards [inj_coe (g+h).property,inj_coe g.property,inj_coe h.property,
        Lp.coeFn_add (inj g.val g.property : CSpace d) (inj h.val h.property : CSpace d)]
        with x h1 h2 h3 h4
      rw [h1,h4,Pi.add_apply,h2,h3]
      simp
    map_smul' := fun c g => by
      apply Subtype.ext
      change (inj _ (c • g).property : CSpace d) = c • (inj g.val g.property : CSpace d)
      apply Lp.ext
      filter_upwards [inj_coe (c • g).property,inj_coe g.property,
        Lp.coeFn_smul c (inj g.val g.property : CSpace d)] with x h1 h2 h3
      rw [h1,h3,Pi.smul_apply,h2]
      simp [Complex.real_smul]
  }
  obtain ⟨L,hL⟩ := J.exists_extend
  exact ⟨L,fun g hg => DFunLike.congr_fun hL ⟨g,hg⟩⟩

theorem weighted_op {a : Euc d → ℝ} (ha : Measurable a)
    (he : ∀ p, a (-p) = a p) (hb : ∀ p, a p ^ 2 ≤ 1 + ‖rad p‖^2)
    {L : (Euc d → ℝ) →ₗ[ℝ] RealSpace d} (hl : ∀ g (hg : compactTest g), L g = inj g hg) :
    ∃ D : RealSpace d →ₗ[ℝ] RealSpace d, ∀ g, compactTest g → Acts a D (L g) := by
  let V := (testFunctions (Set.univ : Set (Euc d))).map L
  have hi (v : V) : ∃ w : RealSpace d, ∀ᵐ p ∂volume,
      hat d w p = (a p:ℂ)*hat d v.val p := by
    obtain ⟨v,g,hg,rfl⟩ := v
    change ∃ w : RealSpace d, ∀ᵐ p ∂volume, hat d w p = (a p:ℂ)*hat d (L g) p
    rw [hl g hg]
    exact test_image he hg (weighted_test ha hb hg)
  obtain ⟨D,hD⟩ := linear_action a V hi
  exact ⟨D, fun g hg => hD _ (Submodule.mem_map.mpr ⟨g,hg,rfl⟩)⟩

def M (d : ℕ) : Symbol d where
  a p := (exterior d).indicator (fun _ => (1:ℝ)) p
  meas := measurable_const.indicator (exterior_meas d)
  even p := by
    have he : -p ∈ exterior d ↔ p ∈ exterior d := by simp [exterior,rad]
    by_cases h : p ∈ exterior d
    · rw [indicator_of_mem (he.mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (mt he.mp h),indicator_of_notMem h]
  small p := by by_cases h : p ∈ exterior d <;> simp [h]

theorem M_hat (u : RealSpace d) : ∀ᵐ p ∂volume,
    hat d ((M d).op u) p = (exterior d).indicator (hat d u) p := by
  filter_upwards [(M d).formula u] with p hp
  rw [hp]
  by_cases h : p ∈ exterior d <;> simp [M,h]

def projection (d : ℕ) : Exterior (RealSpace d) where
  M := (M d).op
  symm := (M d).symmetric
  idem := fun u => by
    apply hat_ext
    filter_upwards [M_hat ((M d).op u),M_hat u] with p h1 h2
    rw [h1]
    by_cases h : p ∈ exterior d
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,h2,indicator_of_notMem h]

theorem hemi_range (p : Euc d) : 0 ≤ hemi p ∧ hemi p ≤ 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖rad p‖]⟩⟩

def full (d : ℕ) : Symbol d where
  a := hemi
  meas := by unfold hemi rad; fun_prop
  even p := by simp [hemi,rad]
  small p := by rw [abs_of_nonneg (hemi_range p).1];exact (hemi_range p).2

def half (d : ℕ) : Symbol d where
  a := low
  meas := by unfold low hemi rad; fun_prop
  even p := by simp [low,hemi,rad]
  small p := by
    unfold low
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using (hemi_range p).2⟩

theorem zero_hemi {p : Euc d} (h : p ∈ exterior d) : hemi p = 0 := by
  have hp : 1 ≤ ‖rad p‖ := h
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith)

theorem half_square (u : RealSpace d) : (half d).op ((half d).op u) = (full d).op u := by
  apply hat_ext
  filter_upwards [(half d).formula ((half d).op u),(half d).formula u,(full d).formula u]
    with p h1 h2 h3
  rw [h1,h2,h3,← mul_assoc,← sq,← Complex.ofReal_pow]
  change ((low p ^ 2 : ℝ):ℂ)*_ = (hemi p:ℂ)*_
  rw [low,Real.sq_sqrt (hemi_range _).1]

def operators (D : RealSpace d →ₗ[ℝ] RealSpace d) : Free (RealSpace d) where
  P := projection d
  F := (full d).op
  S := (half d).op
  symm := (half d).symmetric
  square u v := by rw [← (half d).symmetric ((half d).op u),half_square]
  kill u := by
    apply hat_ext
    rw [map_zero]
    filter_upwards [(full d).formula ((M d).op u),M_hat u,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with p h1 h2 h3
    change hat d ((full d).op ((M d).op u)) p = _
    rw [h1,h2,h3]
    by_cases hp : p ∈ exterior d
    · simp [full,zero_hemi hp]
    · simp [hp]
  kill' u := by
    apply hat_ext
    rw [map_zero]
    filter_upwards [M_hat ((full d).op u),(full d).formula u,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with p h1 h2 h3
    change hat d ((M d).op ((full d).op u)) p = _
    rw [h1,h3]
    by_cases hp : p ∈ exterior d
    · rw [indicator_of_mem hp,h2]
      simp [full,zero_hemi hp]
    · simp [hp]
  high u := ‖D u‖^2
  high_nn _ := sq_nonneg _

theorem hat_mass (u : RealSpace d) : (∫ p, ‖hat d u p‖^2) = ‖u‖^2 := by
  rw [pow_eq]
  have hh := hat_inner u u
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]; exact hh

theorem act_norm {a : Euc d → ℝ} {A : RealSpace d →ₗ[ℝ] RealSpace d} {u : RealSpace d}
    (h : Acts a A u) :
    ∀ᵐ p ∂volume, ‖hat d (A u) p‖^2 = (a p)^2*‖hat d u p‖^2 := by
  filter_upwards [h] with p hp
  rw [hp,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]

theorem symbol_test {g : Euc d → ℝ} (hg : compactTest g)
    {D : RealSpace d →ₗ[ℝ] RealSpace d} (hD : Acts excess D (inj g hg)) :
    ‖(full d).op (inj g hg)‖^2 - ‖D (inj g hg)‖^2 = mass g - energy g := by
  let u := inj g hg
  rw [← inj_mass hg,← (inj_energy hg).2,← hat_mass,← hat_mass,← hat_mass,
    ← integral_sub (pow_int _) (pow_int _),← integral_sub (pow_int _) (inj_energy hg).1]
  refine integral_congr_ae ?_
  filter_upwards [act_norm hD,act_norm (A := (full d).op) (a := hemi) (u := u) ((full d).formula _)]
    with p he hf
  change ‖hat d ((full d).op u) p‖^2 - ‖hat d (D (inj g hg)) p‖^2 =
    ‖hat d u p‖^2 - ‖rad p‖^2 * ‖hat d u p‖^2
  rw [he,hf,← sub_mul,symbol_id]
  ring

theorem quarter_pair {N D : RealSpace d →ₗ[ℝ] RealSpace d} {u v : RealSpace d}
    (hn : Acts high N u) (hn' : Acts high N v) (hd : Acts excess D v) :
    ⟪N u,N v⟫ = ⟪(projection d).M u,D v⟫ := by
  apply Complex.ofReal_injective
  rw [← hat_inner,← hat_inner,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hn,hn',hd,M_hat u] with p hp hp' hq hm
  change inner ℂ (hat d (N u) p) (hat d (N v) p) =
    inner ℂ (hat d ((M d).op u) p) (hat d (D v) p)
  rw [hp,hp',hq,hm,RCLike.inner_apply',RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  have he : (high p:ℂ)^2 = (excess p : ℂ) := by
    rw [← Complex.ofReal_pow,high,Real.sq_sqrt (by unfold excess; positivity)]
  by_cases hx : p ∈ exterior d
  · rw [indicator_of_mem hx,← he]; ring
  · have hh : ‖rad p‖ < 1 := not_le.mp hx
    have hz : excess p = 0 := Real.sqrt_eq_zero_of_nonpos
      (by nlinarith [norm_nonneg (rad p)])
    simp [high,hz]

theorem spectral : SpectralRepresentation := by
  intro d hd
  obtain ⟨L,hL⟩ := test_lift (d-1)
  obtain ⟨D,hD⟩ := weighted_op (a := excess)
    (by unfold excess rad; fun_prop) (fun p => by simp [excess,rad]) excess_bound hL
  obtain ⟨N,hN⟩ := weighted_op (a := high)
    (by unfold high excess rad; fun_prop) (fun p => by simp [high,excess,rad]) high_bound hL
  let W : Multipliers d (RealSpace (d-1)) := {
    L := operators D
    lift := L
    D := D
    N := N
    norm := fun u hu => by rw [hL u hu]; exact inj_mass hu
    symbol := fun u hu => by
      have he := hD u hu
      rw [hL u hu] at he ⊢
      exact symbol_test hu he
    high := fun _ _ => rfl
    quarter := fun u v hu hv => quarter_pair (hN u hu) (hN v hv) (hD v hv)
  }
  refine ⟨RealSpace (d-1),inferInstance,inferInstance,⟨{
    W := W
    hat := hat (d-1)
    inner_eq := hat_inner
    mul_S := (half (d-1)).formula
    mul_F := (full (d-1)).formula
    mul_M := M_hat
    mul_N := hN
    section_proj := ?_
  }⟩⟩
  intro S ho hb
  refine ⟨sectionMask S ho.measurableSet,?_,fun u q => (wave_product ho hb u q).1,
    mask_fourier ho hb⟩
  intro u hu
  change (sectionMask S ho.measurableSet).M (L u) = L u
  rw [hL u ⟨hu.1,hu.2.1,subset_univ _⟩]
  exact mask_on_test ho hu _

end Axial
end Drum
end
