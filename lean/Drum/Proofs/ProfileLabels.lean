-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileMeasure

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Decode the signed height and unit normal from finitely many Gaussian
samples. The phase truncation preserves the exact indicator sign. -/

def sampleVector (U : Set (Euc d)) (x : Euc d) : Euc d :=
  WithLp.toLp 2 fun j => height U (x+axis j) - height U x

def direction (hd : 1 ≤ d) (U : Set (Euc d)) (x : Euc d) :=
  unit hd (sampleVector U x)

def offset (b : Bool) (i : ℕ) (t : ℝ) :=
  if b then max t (1/((i:ℝ)+1)) else min t 0

def signedHeight (U : Set (Euc d)) (i : ℕ) (x : Euc d) : ℝ :=
  if x ∈ U then offset true i (height U x) else offset false i (height U x)

theorem offset_cont (b : Bool) (i : ℕ) : Continuous (offset b i) := by
  unfold offset
  cases b <;> simp <;> fun_prop

theorem height_sign (U : Set (Euc d)) (i : ℕ) (x : Euc d) :
    x ∈ U ↔ 0 < signedHeight U i x := by
  by_cases hx : x ∈ U
  · rw [signedHeight,ite_eq_left hx]
    exact iff_of_true hx (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  · exact iff_of_false hx (by simp [signedHeight,hx,offset])

theorem height_on_side (U : Set (Euc d)) (b : Bool) (i : ℕ) {x : Euc d}
    (hx : x ∈ side b U) :
    signedHeight U i x = offset b i (height U x) := by
  cases b
  · exact ite_eq_right (show x ∉ U from hx)
  · exact ite_eq_left (show x ∈ U from hx)

variable {U : Set (Euc d)} {V : ℕ → Set (Euc d)}
  {k : ℕ → ℕ} {y n : ℕ → Euc d} {e : Euc d}

theorem signed_meas (hd : 1 ≤ d) (hp : Projections d) (hU : IsFiniteVolOpen U) (i : ℕ) :
    Measurable (signedHeight U i) :=
  Measurable.ite hU.1.measurableSet
    ((offset_cont true i).comp (height_cont hd hp hU)).measurable
    ((offset_cont false i).comp (height_cont hd hp hU)).measurable

theorem offset_limit (b : Bool) {r : ℝ} (hr : 0 ≤ r)
    (hk : Tendsto k atTop atTop) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 (sign b * r))) :
    Tendsto (fun i => offset b (k i) (s i)) atTop (𝓝 (sign b*r)) := by
  cases b
  · simp only [offset,sign,Bool.false_eq_true,ite_false,neg_mul,one_mul] at *
    simpa only [min_eq_left (neg_nonpos.mpr hr)] using hs.min (tendsto_const_nhds (x := (0:ℝ)))
  · simp only [offset,sign,ite_true,one_mul] at *
    simpa only [max_eq_left hr, Function.comp_apply] using!
      hs.max (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)

theorem tangent_height (hp : Projections d) (hU : ∀ i, IsFiniteVolOpen (V i))
    (hn : ∀ i, ‖n i‖ = 1) (ht : Tendsto n atTop (𝓝 e))
    (hf : Tendsto (fun i => flaw (V i) (y i) (n i)) atTop (𝓝 0)) (r : Euc d) :
    Tendsto (fun i => height (V i) (y i + r)) atTop (𝓝 ⟪r,e⟫) := by
  have h := tangent_limit hp (fun i => (hU i).1) hn ht hf r
  have H := (quantile_cont (cdf_pos _) (cdf_lt _)).tendsto.comp h
  rwa [quantile_cdf] at H

theorem sample_cont (hd : 1 ≤ d) (hp : Projections d) (hU : IsFiniteVolOpen U) :
    Continuous (sampleVector U) := by
  have hh := height_cont hd hp hU
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun j => (hh.comp (continuous_id.add continuous_const)).sub hh)

theorem direction_meas (hd : 1 ≤ d) (hp : Projections d) (hU : IsFiniteVolOpen U) :
    Measurable (direction hd U) :=
  (unit_meas hd).comp (sample_cont hd hp hU).measurable

theorem tangent_direction (hd : 1 ≤ d) (hp : Projections d)
    (hU : ∀ i, IsFiniteVolOpen (V i))
    (hn : ∀ i, ‖n i‖ = 1) (ht : Tendsto n atTop (𝓝 e))
    (hf : Tendsto (fun i => flaw (V i) (y i) (n i)) atTop (𝓝 0)) (r : Euc d) :
    Tendsto (fun i => direction hd (V i) (y i + r)) atTop (𝓝 e) := by
  have he : ‖e‖ = 1 := tendsto_nhds_unique ht.norm
    (by simp_rw [hn]; exact tendsto_const_nhds)
  have hs : Tendsto (fun i j => height (V i) ((y i+r)+axis j) - height (V i) (y i+r))
      atTop (𝓝 (fun j => e j)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have h := (tangent_height hp hU hn ht hf (r+axis j)).sub (tangent_height hp hU hn ht hf r)
    rw [inner_add_left,real_inner_comm e (axis j),axis_dot,add_sub_cancel_left] at h
    simpa only [add_assoc] using h
  have hs' : Tendsto (fun i => sampleVector (V i) (y i+r)) atTop (𝓝 e) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _).comp hs
  have H := (unit_at hd he).1.tendsto.comp hs'
  rwa [(unit_at hd he).2] at H

theorem projected_back (b : Bool) (e z : Euc d) (l : ℝ) :
    ⟪(1-l) • disp b z,e⟫ = sign b * ((1-l)*⟪z,e⟫) := by
  rw [disp,real_inner_smul_left,real_inner_smul_left]
  ring

theorem tangent_offset (b : Bool) (hp : Projections d)
    (hU : ∀ i, IsFiniteVolOpen (V i)) (hk : Tendsto k atTop atTop)
    (hn : ∀ i, ‖n i‖ = 1) (ht : Tendsto n atTop (𝓝 e))
    (hf : Tendsto (fun i => flaw (V i) (y i) (n i)) atTop (𝓝 0))
    {z : Euc d} (hz : 0 < ⟪z,e⟫) {l : ℝ} (hl : l ∈ unitInterval) :
    Tendsto (fun i => offset b (k i) (height (V i) (back b z (y i) l))) atTop
      (𝓝 (sign b * ((1-l)*⟪z,e⟫))) := by
  have h := tangent_height hp hU hn ht hf ((1-l) • disp b z)
  rw [projected_back] at h
  exact offset_limit b (mul_nonneg (sub_nonneg.mpr hl.2) hz.le) hk h

end Profile
end Drum
end
