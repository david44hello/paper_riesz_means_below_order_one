-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.RecordsDiscrete
public import Drum.Proofs.RecordsAssembly

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Records
variable {d : ℕ} {U : Set (Euc d)} {N E t x y σ : ℝ}

/-- Rounding costs at most one count, and at most the entire index for x < 1. -/
theorem floor_error (hx : 0 ≤ x) : x - (⌊x⌋₊:ℝ) ≤ x ^ ((1:ℝ)/8) := by
  rcases hx.eq_or_lt with heq|hp
  · subst x; norm_num
  rcases le_total x 1 with h|h
  · have h' := Real.rpow_le_rpow_of_exponent_ge hp h (by norm_num : (1:ℝ)/8 ≤ 1)
    rw [Real.rpow_one] at h'
    exact (sub_le_self _ (by positivity)).trans h'
  · have h' := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/8)
    linarith [Nat.lt_floor_add_one x]

def rootIndex (U : Set (Euc d)) (t : ℝ) := (index U t) ^ ((1:ℝ)/8)

theorem root_cont (U : Set (Euc d)) : Continuous (rootIndex U) :=
  (idx_cont U).rpow_const (fun _ => Or.inr (by norm_num))

theorem root_eq (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    rootIndex U t = index U t ^ (-(7:ℝ)/8) * index U t := by
  rw [rootIndex, show (1:ℝ)/8 = -7/8 + 1 by norm_num,
    Real.rpow_add (idx_pos hU ht), Real.rpow_one]

theorem integral_root (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    (∫ u in (0:ℝ)..t, rootIndex U u) = rootIndex U t * t / (nu d / 8 + 1) := by
  let M := weylConst 0 d * vol U
  have hp : 0 < M := mul_pos (weylConst_pos le_rfl d) hU.vol_pos
  have hn := nu_pos hd
  have heq (u : ℝ) (hu : 0 ≤ u) :
      rootIndex U u = M ^ ((1:ℝ)/8) * u ^ (nu d / 8) := by
    change (M*u ^ nu d) ^ ((1:ℝ)/8) = _
    rw [Real.mul_rpow hp.le (Real.rpow_nonneg hu _), ← Real.rpow_mul hu]
    ring_nf
  rw [intervalIntegral.integral_congr
    (g := fun u : ℝ => M ^ ((1:ℝ)/8) * u ^ (nu d / 8))
    (fun u hu => heq u (by rw [Set.uIcc_of_le ht.le] at hu; exact hu.1)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by positivity : nu d / 8 + 1 ≠ 0), sub_zero, heq t ht.le,
    Real.rpow_add ht, Real.rpow_one]
  ring

def rate (d : ℕ) (x : ℝ) := (nu d + 1) / (nu d/8 + 1) * x ^ (-(7:ℝ)/8)

/-- The ratio of the two primitives is decreasing. Its value at the
right endpoint thus controls the ratio of increments over each final
subinterval. This also covers dimensions much larger than the rank. -/
theorem root_rate (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (ht : 0 < t) :
    (∫ u in (0:ℝ)..t, rootIndex U u) =
      rate d (index U t) * (∫ u in (0:ℝ)..t, index U u) := by
  rw [integral_root hd hU ht,root_eq hU ht,integral_idx U ht,fac_one ht]
  have hn := nu_pos hd
  unfold rate index
  field_simp

theorem rate_upper (hd : 2 ≤ d) (hx : 0 < x) :
    rate d x ≤ 8 * x ^ (-(7:ℝ)/8) := by
  have hn := nu_pos hd
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hx _).le
  rw [div_le_iff₀ (by positivity : 0 < nu d / 8 + 1)]
  linarith

theorem root_tail (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (ht : t ∈ Icc 0 E) :
    (∫ u in (0:ℝ)..E, rootIndex U u) - (∫ u in (0:ℝ)..t, rootIndex U u) ≤
    (∫ u in (0:ℝ)..E, rate d (index U E) * index U u) -
      (∫ u in (0:ℝ)..t, rate d (index U E) * index U u) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, root_rate hd hU hE]
  refine sub_le_sub le_rfl ?_
  rcases ht.1.eq_or_lt with he|hp
  · subst t; simp
  rw [root_rate hd hU hp, integral_idx U hp]
  have hn := nu_pos hd
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (idx_pos hU hp) (idx_mono hd hU hp.le ht.2) (by norm_num))
    (by positivity : 0 ≤ (nu d + 1)/(nu d/8+1))) (mul_pos (fac_pos d zero_le_one hp) hU.vol_pos).le

theorem root_weighted (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    (hE : 0 < E) (hs : 0 < σ) (hs' : σ ≤ 1) :
    (∫ u in (0:ℝ)..E, layer σ E u * rootIndex U u) ≤
      8 * index U E ^ (-(7:ℝ)/8) * (factor d σ E * vol U) := by
  let c := rate d (index U E)
  have hi : IntervalIntegrable (index U) volume 0 E := (idx_cont U).intervalIntegrable _ _
  have hr : IntervalIntegrable (rootIndex U) volume 0 E := (root_cont U).intervalIntegrable _ _
  have hwc : IntervalIntegrable (fun t => layer σ E t * (c * index U t)) volume 0 E := by
    simp_rw [mul_left_comm _ c _]
    exact (layer_idx U hs E).const_mul c
  have h := layer_compare hE hs hs' hr (hi.const_mul c)
    ((layer_int hs E).mul_continuousOn (root_cont U).continuousOn) hwc
    (fun _ ha => root_tail hd hU hE ha)
  have hw : (∫ t in (0:ℝ)..E, layer σ E t * index U t) = factor d σ E * vol U :=
    layer_weyl d (vol U) hs hE
  simp_rw [mul_left_comm (layer σ E _) c _] at h
  rw [intervalIntegral.integral_const_mul,hw] at h
  exact h.trans (mul_le_mul_of_nonneg_right (rate_upper hd (idx_pos hU hE))
    (mul_pos (fac_pos d hs.le hE) hU.vol_pos).le)

/-- Bound the rounding error uniformly in the dimension by first
bounding it at order zero and then comparing weighted tails. -/
theorem rounding_bound : Rounding := by
  intro d hd U hU E hE _ σ hs hs'
  rcases hs.eq_or_lt with he|hp
  · subst σ
    have heq : factor d 0 E * vol U = index U E := by
      rw [factor, index, add_zero]; ring
    rw [discrete_zero hd hU hE, heq]
    have h : index U E - (⌊index U E⌋₊:ℝ) ≤ rootIndex U E := floor_error (idx_pos hU hE).le
    have hn : 0 ≤ rootIndex U E := (Real.rpow_pos_of_pos (idx_pos hU hE) _).le
    rw [root_eq hU hE] at h hn
    linarith
  obtain ⟨hf,he⟩ := layer_floor hd hU hE hp
  have hi := layer_idx U hp E
  have hr := (layer_int hp E).mul_continuousOn (root_cont U).continuousOn
  have hh : (∫ t in (0:ℝ)..E, layer σ E t * index U t - layer σ E t * (⌊index U t⌋₊:ℝ)) ≤
      ∫ t in (0:ℝ)..E, layer σ E t * rootIndex U t := by
    refine intervalIntegral.integral_mono_on hE.le (hi.sub hf) hr ?_
    intro t ht
    rw [← mul_sub]
    have hl : 0 ≤ layer σ E t := mul_nonneg hp.le (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    exact mul_le_mul_of_nonneg_left (floor_error (idx_nn hU ht.1)) hl
  have hw : (∫ t in (0:ℝ)..E, layer σ E t * index U t) = factor d σ E * vol U :=
    layer_weyl d (vol U) hp hE
  rw [intervalIntegral.integral_sub hi hf, hw, he] at hh
  linarith [root_weighted hd hU hE hp hs']

end Records
end Drum
end
