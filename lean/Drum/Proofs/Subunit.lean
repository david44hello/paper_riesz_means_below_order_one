-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Scale

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ} {U : Set (Euc d)} {E σ : ℝ}

def CapComparison : Prop :=
  ∀ (f : ℝ → ℝ) (ν σ z A C : ℝ)
    (hν : 1 ≤ ν) (hs : 0 < σ) (hs1 : σ < 1) (hz : 0 < z) (hz1 : z < 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : IntervalIntegrable f volume 0 1)
    (hwf : IntervalIntegrable (fun t => σ * (1-t) ^ (σ-1) * f t) volume 0 1)
    (hl : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -C ≤ f t)
    (ht : (∫ x in (0 : ℝ)..1, f x) = A)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) z, (∫ x in (0 : ℝ)..t, f x) ≤ 7 * t ^ ν * A),
    σ * (1-z) ^ (σ-1) * A * (1 - 7 * (1-σ) * (∫ t in (0 : ℝ)..z, t ^ ν / (1-t))) -
      C * (1-σ) * (1-z) ^ σ ≤ (∫ t in (0 : ℝ)..1, σ * (1-t) ^ (σ-1) * f t)

def LogCap : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    let ν := (d : ℝ) / 2
    let h := (ν + 1)⁻¹
    (∫ E in (0 : ℝ)..(1 - h/10), E ^ ν / (1-E)) < 1.934 + 0.234*h

/-- The one-dimensional interval count, including equality at a mode. -/
def IntervalCount : Prop :=
  ∀ U : Set (Euc 1), IsFiniteVolOpen U → ∀ t : ℝ, 0 < t → 0 ≤ countGap U t

theorem freq_one_positive (hh : HeatComparison) (hd : 1 ≤ d) (hU : IsFiniteVolOpen U)
    {k : ℝ} (hk : 0 < k) : 0 < freq U 1 k :=
  (loss_pos hd hU (timeScale_pos hd zero_le_one hk)).trans_le (hh hd hU hk le_rfl).1

theorem unit_moment (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (hs : 0 < σ) :
    (∫ t in (0:ℝ)..1, layer σ 1 t * countGap U t) = weylConst σ d * freq U σ 1 := by
  have h := (layer_gap hd hU hs zero_lt_one).2
  rw [Real.one_rpow, mul_one, deficit_sqrt U _ zero_lt_one, Real.sqrt_one] at h
  exact h

theorem unit_primitive (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) :
    (∫ t in (0:ℝ)..1, countGap U t) = weylConst 1 d * freq U 1 1 := by
  simpa [layer] using unit_moment hd hU zero_lt_one

/-- The cap with arbitrary endpoint, including the variant used in Section 7. -/
theorem general_cap (hcap : CapComparison) (hh : HeatComparison) (hd : 2 ≤ d)
    (hU : IsFiniteVolOpen U) (hs : 0 < σ) (hs' : σ < 1)
    {z C : ℝ} (hz : 0 < z) (hz' : z < 1) (hC : 0 ≤ C)
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, -C ≤ countGap U t) :
    σ * (1-z) ^ (σ-1) * (weylConst 1 d * freq U 1 1) *
      (1 - 7 * (1-σ) * (∫ t in (0:ℝ)..z, t ^ ((d:ℝ)/2) / (1-t))) -
      C * (1-σ) * (1-z) ^ σ ≤ weylConst σ d * freq U σ 1 := by
  have hd' : 1 ≤ d := by omega
  have hν : 1 ≤ (d:ℝ)/2 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [← unit_moment hd' hU hs]
  refine hcap _ _ _ _ _ _ hν hs hs' hz hz'
    (mul_nonneg (weylConst_pos zero_le_one d).le (freq_one_positive hh hd' hU zero_lt_one).le)
    hC (primitive_gap hd' hU zero_lt_one).1 (layer_gap hd' hU hs zero_lt_one).1
    hl (unit_primitive hd' hU) ?_
  intro t ht
  exact primitive_bound hh hd' hU ht.1 (ht.2.trans hz'.le)

theorem affine_count_constant (d : ℕ) :
    countConstant d ≤ 57.3 - 22 * ((d:ℝ)/2 + 1)⁻¹ := by
  let h := ((d:ℝ)/2 + 1)⁻¹
  have hpos : 0 < h := by unfold h; positivity
  have hh : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (d:ℝ) / (d + 2) by positivity)
  have he : 2 * (d:ℝ) / (d + 2) = 2 * (1 - h) := by
    unfold h
    field_simp
    ring
  unfold countConstant
  change _ ≤ 57.3 - 22*h
  rw [he]
  rw [he] at hsq
  have hx : (32 * Real.sqrt (2 * (1-h))) ^ 2 ≤ (45.3 - 22*h) ^ 2 := by
    nlinarith [sq_nonneg h]
  linarith [le_of_sq_le_sq hx (by linarith : 0 ≤ (45.3:ℝ) - 22*h)]

theorem capped_coefficient (hc : LogCap) (hd : 2 ≤ d)
    (hs : 19 / 20 ≤ σ) (hs' : σ < 1) :
    let h := ((d:ℝ)/2 + 1)⁻¹
    let I := ∫ t in (0:ℝ)..(1-h/10), t ^ ((d:ℝ)/2) / (1-t)
    1 / 50 ≤ 1 - (1-σ) * (7*I + countConstant d / (10*σ)) := by
  intro h I
  have hi : I < 1.934 + 0.234*h := hc d hd
  have hp : 0 < h := by unfold h; positivity
  have he : countConstant d / (10*σ) ≤ 2 / 19 * countConstant d := by
    rw [div_le_iff₀ (by linarith : 0 < 10 * σ)]
    have hC : 0 ≤ countConstant d := by unfold countConstant; positivity
    nlinarith
  have hC : countConstant d ≤ 57.3 - 22*h := affine_count_constant d
  have hn : 7 * I + countConstant d / (10*σ) ≤ 19.57 := by linarith
  linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hs'.le)]

theorem cap_factor (d : ℕ) (hs : 0 < σ) (hs' : σ < 1) :
    σ * weylConst σ d ≤
      σ * (((d:ℝ)/2 + 1)⁻¹ / 10) ^ (σ-1) * weylConst 1 d := by
  let q := (d:ℝ)/2 + 1
  have hq : 0 < q := by unfold q; positivity
  have hb : 1 + (d:ℝ)/2 + σ ≤ (q⁻¹ / 10)⁻¹ := by
    rw [inv_div, div_inv_eq_mul]
    unfold q
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have he := Real.rpow_le_rpow (by positivity) hb (sub_nonneg.mpr hs'.le)
  rw [Real.inv_rpow (by positivity : 0 ≤ q⁻¹ / 10), ← Real.rpow_neg (by positivity : 0 ≤ q⁻¹ / 10),
    neg_sub] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((weyl_order_bound d hs hs').trans
    (mul_le_mul_of_nonneg_right he (weylConst_pos zero_le_one d).le)) hs.le

/-- All dimensions d ≥ 2. Capping the singular part makes the loss
less than 49/50 of the main contribution. -/
theorem capped_below (hcap : CapComparison) (hc : LogCap) (hh : HeatComparison)
    (hcount : CountError) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hs : 19 / 20 ≤ σ) (hs' : σ < 1) :
    freq U 1 1 / 100 ≤ freq U σ 1 := by
  have hd' : 1 ≤ d := by omega
  have hs0 : 0 < σ := by linarith
  have hv := freq_one_positive hh hd' hU zero_lt_one
  have hw0 := weylConst_pos (σ := 0) le_rfl d
  have hw1 := weylConst_pos zero_le_one d
  have hw := weylConst_pos hs0.le d
  let h := ((d:ℝ)/2 + 1)⁻¹
  let u := h / 10
  let I := ∫ t in (0 : ℝ)..(1-u), t ^ ((d:ℝ)/2) / (1-t)
  let C := countConstant d
  let F := freq U 1 1
  let A := weylConst 1 d * F
  let b := σ * u ^ (σ - 1)
  have hC : 0 ≤ C := by unfold C countConstant; positivity
  have hh0 : 0 < h := by unfold h; positivity
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < 1 := by unfold u; linarith
  have hF : 0 < F := hv
  have hA : 0 < A := mul_pos hw1 hv
  have hb : 0 < b := by unfold b; positivity
  have hlow : ∀ t ∈ Ioo (0:ℝ) 1, -(C * weylConst 0 d * F) ≤ countGap U t := by
    intro t ht
    have hx : t ^ (((d:ℝ)-1)/2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le
      (by have h : (1:ℝ) ≤ d := by exact_mod_cast hd'
          linarith)
    refine le_trans ?_ ((hcount hd).2 hU ht.1 ht.2.le)
    change _ ≤ -C * weylConst 0 d * t ^ (((d:ℝ)-1)/2) * F
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ C * weylConst 0 d * F by positivity)]
  have H := general_cap hcap hh hd hU hs0 hs' (sub_pos.mpr hu') (sub_lt_self 1 hu)
    (by positivity : 0 ≤ C * weylConst 0 d * F) hlow
  rw [sub_sub_cancel] at H
  have hn : 1 / 50 ≤ 1 - (1-σ) * (7*I + C / (10*σ)) := capped_coefficient hc hd hs hs'
  have he : b * A * (1 - (1-σ) * (7*I + C / (10*σ))) =
      b * A * (1 - 7*(1-σ)*I) - C * weylConst 0 d * F * (1-σ) * u ^ σ := by
    have hur : u ^ σ = u ^ (σ-1) * u := by
      rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
    rw [hur]
    have ha : A = (10*u) * weylConst 0 d * F := by
      unfold A u h
      rw [weyl_one]
      ring
    rw [ha]
    unfold b
    field_simp
    <;> ring
  have hb' : σ * weylConst σ d ≤ b * weylConst 1 d := cap_factor d hs0 hs'
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ σ * weylConst σ d * F * (1/50) := by
      change weylConst σ d * (F / 100) ≤ _
      linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hw hF).le, mul_pos hw hF]
    _ ≤ b * weylConst 1 d * F * (1/50) := by gcongr
    _ = b * A * (1/50) := by unfold A; ring
    _ ≤ b * A * (1 - (1-σ) * (7*I + C / (10*σ))) :=
      mul_le_mul_of_nonneg_left hn (mul_pos hb hA).le
    _ ≤ _ := by rw [he]; exact H

theorem interval_below (hint : IntervalCount) (hh : HeatComparison)
    {U : Set (Euc 1)} (hU : IsFiniteVolOpen U) (hs : 19 / 20 ≤ σ) (hs' : σ < 1) :
    freq U 1 1 / 100 ≤ freq U σ 1 := by
  have hs0 : 0 < σ := by linarith
  have hv := freq_one_positive hh le_rfl hU zero_lt_one
  have hw := weylConst_pos hs0.le 1
  have hw1 := weylConst_pos zero_le_one 1
  have hw' : weylConst σ 1 ≤ 3 * weylConst 1 1 := by
    refine (weyl_order_bound _ hs0 hs').trans (mul_le_mul_of_nonneg_right ?_ hw1.le)
    have h : 1 ≤ 1 + ((1:ℕ):ℝ)/2 + σ := by norm_num; linarith
    refine (Real.rpow_le_rpow_of_exponent_le h (show 1-σ ≤ 1 by linarith)).trans ?_
    rw [Real.rpow_one]
    norm_num
    linarith
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ σ * (weylConst 1 1 * freq U 1 1) := by
      nlinarith only [mul_le_mul_of_nonneg_right hw' hv.le,
        mul_le_mul_of_nonneg_right hs (mul_pos hw1 hv).le, mul_pos hw1 hv]
    _ = ∫ t in (0:ℝ)..1, σ * countGap U t := by
      rw [intervalIntegral.integral_const_mul, unit_primitive le_rfl hU]
    _ ≤ ∫ t in (0:ℝ)..1, layer σ 1 t * countGap U t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((primitive_gap le_rfl hU zero_lt_one).1.const_mul _)
        (layer_gap le_rfl hU hs0 zero_lt_one).1 ?_
      intro t ht
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs0.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr ht.2)
          (sub_le_self _ ht.1.le) (sub_nonpos.mpr hs'.le))) (hint U hU t ht.1)
    _ = _ := unit_moment le_rfl hU hs0

theorem belowOne_proof (hcap : CapComparison) (hc : LogCap) (hint : IntervalCount)
    (hh : HeatComparison) (hcount : CountError) : BelowOne := by
  intro d hd U hU k σ hk hs hs'
  have ht := timeScale_pos hd zero_le_one hk
  refine ⟨div_pos (loss_pos hd hU ht) (by norm_num),
    div_le_div_of_nonneg_right (hh hd hU hk le_rfl).1 (by norm_num), ?_⟩
  rcases hs'.eq_or_lt with rfl | hlt
  · linarith [freq_one_positive hh hd hU hk]
  have hs0 : 0 < σ := by linarith
  have hUk := dilate_open hU hk
  have h : freq (dilateSet k U) 1 1 / 100 ≤ freq (dilateSet k U) σ 1 := by
    rcases eq_or_lt_of_le hd with he | he
    · subst d
      exact interval_below hint hh hUk hs hlt
    · exact capped_below hcap hc hh hcount he hUk hs hlt
  rw [dilate_freq hU hk zero_lt_one, dilate_freq hU hk hs0, mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hk d)

theorem strictBound_proof (hh : HeatComparison) (hb : BelowOne) : StrictBound := by
  intro d hd U hU k σ hk hs
  have hs0 : 0 < σ := by linarith
  have h : 0 < freq U σ k := by
    rcases le_total 1 σ with h | h
    · exact (loss_pos hd hU (timeScale_pos hd hs0.le hk)).trans_le (hh hd hU hk h).1
    · obtain ⟨hp, h1, h2⟩ := hb hd hU hk hs h
      exact hp.trans_le (h1.trans h2)
  have hw := weylConst_pos hs0.le d
  rw [freq, riesz, if_neg hs0.ne', sub_pos, div_lt_iff₀ (by positivity)] at h
  convert h using 1
  ring

end Drum
end
