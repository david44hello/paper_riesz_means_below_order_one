-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ObstacleTrialCutoff
public import Drum.Proofs.ObstacleTrialIteration

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {t : ℝ}

variable {u f : Euc d → ℝ} {v y : ℕ → Euc d → ℝ}

theorem limit_cont (hu : u ∈ testFunctions univ) : Continuous (limit u) :=
  (continuous_const.sub (hu.1.continuous.pow 2)).max continuous_const

theorem mass_limit (hu : u ∈ testFunctions univ) (hf : MemLp f 2) :
    Tendsto (fun n => mass (cutoff n u * f)) atTop (𝓝 (mass (limit u * f))) := by
  unfold mass
  refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
    (fun n => (sqInt (multLp (cutoff_smooth hu n).continuous (cutoff_bound n u) hf)).aestronglyMeasurable)
    (sqInt hf) (fun n => ?_) ?_
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.mul_apply, mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (cutoff_bound n u x) 2
  · exact ae_of_all _ fun x => ((cutoff_limit u x).mul_const (f x)).pow 2

/-- The finite variational estimate for the nonsmooth limiting cutoff. -/
theorem sum_bound (hs : Modes S v) (ht : Trace (S \ K) t y)
    (hu : u ∈ testFunctions univ)
    (ho : ∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ u x) (I : Finset ℕ) :
    ∑ j ∈ I, ((t - dirichletEig0 S j) * mass (limit u * v j) - quad (penalty u) (v j))
      ≤ riesz (S \ K) 1 t := by
  have hlim : Tendsto (fun n => ∑ j ∈ I,
      ((t - dirichletEig0 S j) * mass (cutoff n u * v j) - quad (penalty u) (v j))) atTop
      (𝓝 (∑ j ∈ I, ((t - dirichletEig0 S j) * mass (limit u * v j) - quad (penalty u) (v j)))) :=
    tendsto_finsetSum _ fun j _ => ((mass_limit hu (hs.lp j)).const_mul _).sub_const _
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (ht.sum hs (cutoff_smooth hu n).continuous (cutoff_bound n u) I)
  exact Finset.sum_le_sum fun j _ => (cutoff_cut hu ho n).mode hs ht j

theorem integral_bound (hs : Modes S v) (ht : Trace (S \ K) t y)
    (hu : u ∈ testFunctions univ)
    (ho : ∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ u x) (I : Finset ℕ) :
    let g := fun x => limit u x ^ 2 * (∑ j ∈ I, (t - dirichletEig0 S j) * v j x ^ 2) -
      penalty u x * ∑ j ∈ I, v j x ^ 2
    Integrable g ∧ (∫ x, g x) ≤ riesz (S \ K) 1 t := by
  intro g
  let F := fun j x => (t - dirichletEig0 S j) * (limit u * v j) x ^ 2 - penalty u x * v j x ^ 2
  have ha (j : ℕ) := (sqInt (multLp (limit_cont hu) (limit_bound u) (hs.lp j))).const_mul
    (t - dirichletEig0 S j)
  have hb (j : ℕ) := (penalty_mult hu).int (hs.lp j)
  have hi (j : ℕ) (_ : j ∈ I) : Integrable (F j) := (ha j).sub (hb j)
  have he : g = fun x => ∑ j ∈ I, F j x := by
    funext x
    unfold g
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [F, Pi.mul_apply]; ring
  rw [he, integral_finsetSum I hi]
  refine ⟨integrable_finsetSum I hi, le_trans (le_of_eq ?_) (sum_bound hs ht hu ho I)⟩
  exact Finset.sum_congr rfl fun j _ => by
    unfold F
    rw [integral_sub (ha j) (hb j), integral_const_mul]
    rfl

theorem weighted (hd : 1 ≤ d) (hS : IsFiniteVolOpen S) (hs : Modes S v) (t : ℝ) :
    let R := fun x => ∑ j ∈ indices S t, (t - dirichletEig0 S j) * v j x ^ 2
    Integrable R ∧ riesz S 1 t = ∫ x, R x := by
  intro R
  have hi (j : ℕ) (_ : j ∈ indices S t) : Integrable (fun x => (t - dirichletEig0 S j) * v j x ^ 2) :=
    (sqInt (hs.lp j)).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold R
  rw [integral_finsetSum _ hi, riesz_one hd hS]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ← mass, hs.normal, mul_one]

/-- We only need one representative at each chosen energy. Resetting
on a null set preserves both Parseval identities and normalization. -/
theorem Expansion.congr (hv : Expansion S v) (he : ∀ j, v j =ᵐ[volume] y j) : Expansion S y := by
  have hi (j : ℕ) (f : Euc d → ℝ) : l2Inner (y j) f = l2Inner (v j) f := by
    apply integral_congr_ae
    filter_upwards [he j] with x hx
    rw [hx]
  constructor
  · intro j
    refine ⟨(hv.1 j).1.ae_eq (he j), Eq.trans ?_ (hv.1 j).2⟩
    apply integral_congr_ae
    filter_upwards [he j] with x hx
    rw [hx]
  · intro f hf
    simp only [hi]
    exact hv.2 f hf

/-- Replace representatives only where the finite density estimate fails. -/
theorem Expansion.representatives (hv : Expansion S v) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ᵐ x ∂volume, ∑ j ∈ indices S t, v j x ^ 2 ≤ B) :
    ∃ y, Expansion S y ∧ ∀ x, ∑ j ∈ indices S t, y j x ^ 2 ≤ B := by
  let good := fun x => ∑ j ∈ indices S t, v j x ^ 2 ≤ B
  let y := fun j x => if good x then v j x else (0 : ℝ)
  refine ⟨y, hv.congr ?_, fun x => ?_⟩
  · intro j
    filter_upwards [hh] with x hx
    exact (ite_eq_left (show good x from hx)).symm
  · by_cases hx : good x
    · simpa only [y, ite_eq_left hx] using (show ∑ j ∈ indices S t, v j x ^ 2 ≤ B from hx)
    · simpa [y, hx] using hB

theorem densities (hd : 2 ≤ d) (hS : IsFiniteVolOpen S) (ht' : t ≤ 1) (v : ℕ → Euc d → ℝ)
    (x : Euc d) :
    let N := ∑ j ∈ indices S t, v j x ^ 2
    let R := ∑ j ∈ indices S t, (t - dirichletEig0 S j) * v j x ^ 2
    0 ≤ R ∧ R ≤ N := by
  refine ⟨Finset.sum_nonneg ?_, Finset.sum_le_sum ?_⟩
  · exact fun j hj => mul_nonneg (sub_nonneg.mpr ((mem_indices (by omega) hS j).mp hj).le)
      (sq_nonneg _)
  · exact fun j _ => mul_le_of_le_one_left (sq_nonneg _) ((sub_le_self _
      (dirichletEig0_nonneg S j)).trans ht')

/-- Abstract the density calculation from the rest of the upper bound. -/
theorem of_density (data : SpectralData) (hd : 2 ≤ d) {B : ℝ} (hB : 0 < B)
    (hdens : ∀ {S : Set (Euc d)}, IsFiniteVolOpen S → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ v, Expansion S v ∧ ∀ᵐ x ∂volume, ∑ j ∈ indices S t, v j x ^ 2 ≤ B * t) :
    ObstacleTrials d B := by
  intro S K hS hK _ u hu ho t ht ht'
  obtain ⟨v, hv, hh⟩ := hdens hS t ht ht'
  obtain ⟨z, hz, hz'⟩ := hv.representatives (mul_pos hB ht).le hh
  have hm := hz.modes (by omega) hS
  obtain ⟨y, hy⟩ := trace_exists data hd (hS.1.sdiff hK.isClosed)
    ((measure_mono Set.sdiff_subset).trans_lt hS.2.2) t
  obtain ⟨hi, he⟩ := weighted (by omega) hS hm t
  exact ⟨z, hi, he, fun x => ⟨(densities hd hS ht' z x).1, (densities hd hS ht' z x).2, hz' x⟩,
    integral_bound hm hy hu ho (indices S t)⟩

/-- Spectral properties for the heat-based variant. The first conjunct is the normalized
smooth-core expansion used elsewhere in the project. The second is
free heat domination at each time, with time-dependent null sets. -/
def DirichletData : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {S : Set (Euc d)}, IsFiniteVolOpen S →
    ∃ v, Expansion S v ∧ ∀ s : ℝ, 0 < s → ∀ᵐ x ∂volume, HeatAt S v s x

end ObstacleTrial

open ObstacleTrial in
/-- Upper trial estimate of Proposition A5.1 from the normalized core
expansion and diagonal heat kernel domination. -/
theorem obstacleTrials_heat (data : ObstacleTrial.DirichletData) :
    ∀ d : ℕ, 2 ≤ d → ∃ B : ℝ, 0 < B ∧ ObstacleTrials d B := by
  have hs : SpectralData := by
    intro d hd S hS
    obtain ⟨v, hv, _⟩ := data hd hS
    exact ⟨v, hv.modes (by omega) hS⟩
  intro d hd
  refine ⟨constant d, constant_pos d, of_density hs hd (constant_pos d) ?_⟩
  intro S hS t ht ht'
  obtain ⟨v, hv, hh⟩ := data hd hS
  refine ⟨v, hv, ?_⟩
  filter_upwards [hh t⁻¹ (inv_pos.mpr ht)] with x hx
  exact density hd hS ht ht' x hx


/-- This is definitionally `Drum.Trial.DirichletExpansion` from
Drum.Defs.Trial. We avoid the dependency on the projection modules. -/
def ObstacleTrial.CoreData : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {S : Set (Euc d)}, IsFiniteVolOpen S →
    ∃ v, ObstacleTrial.Expansion S v

open ObstacleTrial in
/-- Upper trial estimate of Proposition A5.1. Only the two core
Parseval identities in a normalized family are used. -/
theorem obstacleTrials_proof (data : ObstacleTrial.CoreData) :
    ∀ d : ℕ, 2 ≤ d → ∃ B : ℝ, 0 < B ∧ ObstacleTrials d B := by
  have hs : SpectralData := by
    intro d hd S hS
    obtain ⟨v, hv⟩ := data (by omega) hS
    exact ⟨v, hv.modes (by omega) hS⟩
  intro d hd
  have hB := sq_pos_of_pos (height_pos d)
  refine ⟨height d ^ 2, hB, of_density hs hd hB ?_⟩
  intro S hS t ht ht'
  obtain ⟨v, hv⟩ := data (by omega) hS
  exact ⟨v, hv, local_density hd hS (hv.modes (by omega) hS) ht ht'⟩

end Drum
end
