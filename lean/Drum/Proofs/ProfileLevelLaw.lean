-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.ProfileObservables

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Profile
open Moving
variable {d : ℕ}

/-! Sum the two weighted tests before cancelling the fixed floor. -/

variable {U : ℕ → Set (Euc d)} {V : ℕ → Euc d → ℝ} {g : ℝ → ℝ} {f : Euc d → ℝ}

theorem level_test (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d)
    (hU : ∀ i, IsFiniteVolOpen (U i)) (hf : Flat U) (hv : Approximate U V)
    (hg : Test01 g) (hs : HasCompactSupport g) (hF : Test01 f) :
    (∀ i, Integrable (fun x => g (signedHeight (U i) i x) * f (direction hd (U i) x))) ∧
      Tendsto (fun i => (∫ x, g (signedHeight (U i) i x) * f (direction hd (U i) x)) / scale U i -
        (∫ t, g t) * ∫ n, f n ∂normalMeasure hd (V i)) atTop (𝓝 0) := by
  obtain ⟨R,_,hR⟩ := height_support hs
  let δ := 1 - cdf R
  have hδ : 0 < δ := sub_pos.mpr (cdf_lt R)
  let A (b : Bool) (i : ℕ) (x : Euc d) :=
    weight b (U i) x * observation hd (U i) b i g f δ x
  have hi (b : Bool) (i : ℕ) : Integrable (A b i) :=
    (tested_int hp (hU i) (observation_probe hd hp (hU i) b i hg hF hδ) b).1
  let J (b : Bool) (e : Euc d) := δ * amplitude b g * f e
  have hc (b : Bool) : Continuous (J b) := continuous_const.mul hF.1
  have ht (b : Bool) : Tendsto (fun i => (∫ x, A b i x) / scale U i -
      ∫ n, J b n ∂normalMeasure hd (V i)) atTop (𝓝 0) :=
    test_limit hd hp hr hU hf hv (observation_pattern hd hp hU b hg hF hδ)
      (hc b) (fun e _ => scalar_obs_ideal b hR f e)
  let P i x := g (signedHeight (U i) i x) * f (direction hd (U i) x)
  have he (i : ℕ) (x : Euc d) : A true i x + A false i x = δ * P i x :=
    combined_observation hd hp (hU i) i hR f x
  constructor
  · intro i
    refine (((hi true i).add (hi false i)).div_const δ).congr (Eventually.of_forall ?_)
    intro x
    change (A true i x + A false i x)/δ = P i x
    rw [he,mul_div_cancel_left₀ _ hδ.ne']
  have h := ((ht true).add (ht false)).div_const δ
  rw [zero_add,zero_div] at h
  refine h.congr fun i => ?_
  have h1 : (∫ x, A true i x) + (∫ x, A false i x) = δ * ∫ x, P i x := by
    rw [← integral_add (hi true i) (hi false i)]
    simp_rw [he,integral_const_mul]
  have h2 : (∫ n, J true n ∂normalMeasure hd (V i)) +
      (∫ n, J false n ∂normalMeasure hd (V i)) =
      δ * (∫ t, g t) * (∫ n, f n ∂normalMeasure hd (V i)) := by
    unfold J
    rw [integral_const_mul, integral_const_mul, ← amplitude_sum hg hs]
    ring
  rw [sub_add_sub_comm,← add_div,h1,h2]
  change _ = (∫ x, P i x)/scale U i - _
  rw [sub_div,div_right_comm _ (scale U i) δ,mul_div_cancel_left₀ _ hδ.ne',
    mul_assoc δ, mul_div_cancel_left₀ _ hδ.ne']

theorem levels_proof (hd : 1 ≤ d) (hp : Projections d) (hr : Radial d) (h : Recovery d) :
    Levels (charts hd) := by
  intro U hU hf
  refine ⟨fun i => ⟨signed_meas hd hp (hU i) i,direction_meas hd hp (hU i)⟩,?_⟩
  intro g hg hs f hF
  obtain ⟨hi,ht⟩ := level_test hd hp hr hU hf (chosen_spec h hU hf) hg hs hF
  exact ⟨Eventually.of_forall hi,ht⟩

end Profile
end Drum
end
