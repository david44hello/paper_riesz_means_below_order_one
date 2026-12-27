-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksFlat
public import Drum.Proofs.LocalRanksEnlarge

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ}

/-- A6 uses additive convergence in the normalization of the transfer
theorem, uniformly on compact positive windows. -/
def UniformDeficit (V W : ℕ → Set (Euc d)) :=
  ∀ a B δ ε : ℝ, 0 < a → a ≤ B → 0 < δ → 0 < ε →
    ∀ᶠ i in atTop, ∀ E ∈ Set.Icc a B, ∀ σ ∈ Set.Icc δ 1,
      |deficit (W i) σ E / sizeAtOne (V i) - surfaceCoeff d σ / Real.sqrt E| ≤ ε

variable {V W : ℕ → Set (Euc d)}

theorem approximates_of_uniform (hd : 2 ≤ d) (hU : ∀ i, IsFiniteVolOpen (V i))
    (hf : Flat V) (hS : ∀ i, IsFiniteVolOpen (W i)) (hsub : ∀ i, V i ⊆ W i)
    (hv : Tendsto (fun i => vol (W i \ V i) / sizeAtOne (V i)) atTop (𝓝 0))
    (hu : UniformDeficit V W) : Approximates V W := by
  intro a B δ η ha hab hδ hη
  let C := surfaceCoeff d 0 / Real.sqrt B
  have hB := ha.trans_le hab
  have hc : 0 < C := div_pos (coeff_pos le_rfl) (Real.sqrt_pos.mpr hB)
  have he : 0 < η * C / 2 := by positivity
  filter_upwards [size_positive hf, hv.eventually (gt_mem_nhds he),
    hu a B δ _ ha hab hδ he] with i hm hv' hu'
  intro E hE σ hσ
  have hE' := ha.trans_le hE.1
  have hl : C ≤ surfaceCoeff d σ / Real.sqrt E :=
    (div_le_div_of_nonneg_left (coeff_pos le_rfl).le (Real.sqrt_pos.mpr hE')
      (Real.sqrt_le_sqrt hE.2)).trans
      (div_le_div_of_nonneg_right (coeff_le hd (hδ.trans_le hσ.1).le) (Real.sqrt_nonneg _))
  have hv'' : vol (W i) - vol (V i) < η * C / 2 * sizeAtOne (V i) := by
    rw [← show vol (W i \ V i) = vol (W i) - vol (V i) from
      measureReal_sdiff (hsub i) (hU i).1.measurableSet (hS i).2.2.ne]
    exact (div_lt_iff₀ hm).mp hv'
  obtain ⟨hlow,hhigh⟩ := abs_le.mp (hu' E hE σ hσ)
  rw [le_sub_iff_add_le,le_div_iff₀ hm] at hlow
  rw [sub_le_iff_le_add,div_le_iff₀ hm] at hhigh
  have hmain : mainTerm (V i) σ E = surfaceCoeff d σ / Real.sqrt E * sizeAtOne (V i) := by
    rw [mainTerm,neg_div,Real.rpow_neg hE'.le,← Real.sqrt_eq_rpow]
    ring
  have h1 := mul_le_mul_of_nonneg_right hl (mul_pos hη hm).le
  unfold Approx adjusted
  rw [hmain]
  constructor <;> linarith only [hlow,hhigh,hv'',h1,mul_pos he hm]

/-- Specialization to moving domains. -/
theorem sharpEnlargement_of_uniform (h :
    ∀ {d : ℕ}, 2 ≤ d → ∀ {V : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (V i)) →
      Flat V → ∃ W : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (W i)) ∧ (∀ i, V i ⊆ W i) ∧
        Tendsto (fun i => vol (W i \ V i) / sizeAtOne (V i)) atTop (𝓝 0) ∧
        UniformDeficit V W) : SharpEnlargement := by
  intro d hd U hU hf
  obtain ⟨S,hS,hsub,hv,hu⟩ := h hd hU hf
  exact ⟨S,fun i => ⟨hS i,hsub i⟩,approximates_of_uniform hd hU hf hS hsub hv hu⟩

end LocalRanks

open LocalRanks in
/-- A7.1. All record selection, fractional orders and integer packing are local.
The analytic inputs are the earlier comparison theorems and A6 enlargement. -/
theorem movingRanks_proof (disc : DiscreteComparison) (signed : SignedBound)
    (heat : HeatComparison) (enlarge : SharpEnlargement) : MovingRanks := by
  intro d hd U hU hflat b ε hb hε he
  obtain ⟨S,hS,happ⟩ := enlarge hd hU hflat
  have hM := flatGrowth_proof hd hU hflat
  have hb' : 0 < b := by linarith
  have hB : 1 ≤ atRank d b := Real.one_le_rpow hb.le (by positivity)
  have hδ := (show 0 < ε / 8 by positivity)
  have hr := show 0 < ε * (b - 1) * b ^ (1 / (d : ℝ)) / 64 from
    div_pos (mul_pos (mul_pos hε (sub_pos.mpr hb)) (Real.rpow_pos_of_pos hb' _)) (by norm_num)
  filter_upwards [good_scales hU hb hε hM (flatRatio_proof hd hU hflat),
    uniform_curve heat hd hS hM happ hb hr,
    happ 1 (atRank d b) (ε / 8) (1 / 2) one_pos hB hδ (by norm_num)] with i hs hc ha
  have hm := medium_of_approx hd (hU i) (hS i).1 (hS i).2 hδ ha
  apply blocks_of_records disc riemann_proof hd (hU i) hb hε he hδ le_rfl hs hm
  apply records hd (hU i) (hS i).1 (hS i).2 hs.1 hb hε he hc
  intro E hE
  exact count_upper signed heat hd (hS i).1 (hS i).2 hs.1 (zero_lt_one.trans_le hE.1)
    (ha E hE 1 ⟨by linarith,le_rfl⟩)

end Drum
end
