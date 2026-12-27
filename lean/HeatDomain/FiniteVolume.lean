-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Sum the eigenvalues of finite-volume open sets through bounded exhaustion.
module
public import HeatDomain.Identification
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

theorem eventually_regular (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) :
    ∀ᶠ n in atTop, RegularData (sectionAt U n) := by
  obtain ⟨x, hx⟩ := hne
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist x 0)] with n hn
  exact ⟨hd, section_open ho _, section_bounded _ _, x, hx, hn⟩

theorem tests_available (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (k : ℕ) :
    (dirichletUpperBounds U k).Nonempty := by
  obtain ⟨n, hn⟩ := (eventually_regular hd ho hne).exists
  exact ((bounded_identification hn).1 k).mono
    (dirichletUpperBounds_mono Set.inter_subset_left k)

theorem eigenvalue_mono_domain (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty)
    (huv : U ⊆ V) (k : ℕ) : eigenvalue V k ≤ eigenvalue U k :=
  eigenvalue_anti_domain huv (tests_available hd ho hne k) (fun _ h => bound_nonneg h)

theorem tendsto_eigenvalue (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (k : ℕ) :
    Tendsto (fun n => eigenvalue (sectionAt U n) k) atTop (𝓝 (eigenvalue U k)) :=
  tendsto_eigenvalue_inter_ball U k
    ((eventually_regular hd ho hne).mono fun _ h => (bounded_identification h).1 k)
    (fun _ h => bound_nonneg h) (fun _ _ h => bound_nonneg h)

theorem eigenvalue_monotone (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) :
    Monotone (eigenvalue U) :=
  fun i j hij => le_of_tendsto_of_tendsto (tendsto_eigenvalue hd ho hne i)
    (tendsto_eigenvalue hd ho hne j)
    ((eventually_regular hd ho hne).mono fun _ h => (bounded_identification h).2.1 hij)

theorem eigenvalue_nonneg (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty) (k : ℕ) :
    0 ≤ eigenvalue U k :=
  le_csInf (tests_available hd ho hne k) fun _ h => bound_nonneg h

/-- The trace formula for every nonempty open set of finite measure. First bound each finite
sum by the diagonal integral. Only then interchange the infinite sum and the exhaustion. -/
theorem hasSum_heatTrace (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty)
    (hv : volume U ≠ ⊤) (ht : 0 < t) :
    HasSum (fun k => Real.exp (-t * eigenvalue U k)) (diagonalIntegral U t) := by
  let f := fun (n k : ℕ) => Real.exp (-t * eigenvalue (sectionAt U n) k)
  let g := fun k => Real.exp (-t * eigenvalue U k)
  have hlim (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (g k)) :=
    ((tendsto_eigenvalue hd ho hne k).const_mul (-t)).rexp
  have hstage : ∀ᶠ n in atTop, HasSum (f n) (diagonalIntegral (sectionAt U n) t) :=
    (eventually_regular hd ho hne).mono fun _ h => (bounded_identification h).2.2.2.2 ht
  have hdiag := tendsto_diagonalIntegral ho hv ht
  have hs : Summable g := by
    refine summable_of_sum_le (c := diagonalIntegral U t) (fun _ => (Real.exp_pos _).le) fun F => ?_
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum F (fun k _ => hlim k)) hdiag ?_
    filter_upwards [hstage] with n hn
    exact (hn.summable.sum_le_tsum F (fun _ _ => (Real.exp_pos _).le)).trans_eq hn.tsum_eq
  have hb : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ g k := by
    filter_upwards [eventually_regular hd ho hne] with n hn k
    unfold f g
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (eigenvalue_mono_domain hd hn.isOpen hn.nonempty Set.inter_subset_left k)
      (neg_nonpos.mpr ht.le))
  have hl := tendsto_tsum_of_dominated_convergence (f := f) (g := g) hs hlim hb
  have hval : (∑' k, g k) = diagonalIntegral U t :=
    tendsto_nhds_unique (hl.congr' (hstage.mono fun _ h => h.tsum_eq)) hdiag
  rw [← hval]
  exact hs.hasSum

theorem heatTrace_eq_integral (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    heatTrace U t = ∫ x in U, kernel U t x x := by
  by_cases h : U = ∅
  · simp [heatTrace, h]
  rw [heatTrace, ite_eq_right h]
  exact (hasSum_heatTrace hd ho (Set.ne_empty_iff_nonempty.mp h) hv ht).tsum_eq

theorem heatTrace_le (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    heatTrace U t ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (volume U).toReal := by
  rw [heatTrace_eq_integral hd ho hv ht]
  exact diagonalIntegral_le ho hv ht

theorem eigenvalue_atTop (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty)
    (hv : volume U ≠ ⊤) : Tendsto (eigenvalue U) atTop atTop := by
  have hz := (hasSum_heatTrace hd ho hne hv one_pos).summable.tendsto_atTop_zero
  refine tendsto_atTop.2 fun L => ?_
  filter_upwards [hz.eventually (gt_mem_nhds (Real.exp_pos (-L)))] with k hk
  have he : -1 * eigenvalue U k < -L := Real.exp_lt_exp.mp hk
  linarith

theorem count_le (hd : 1 ≤ d) (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (ht : 0 < t) (E : ℝ) :
    (count U E : ℝ) ≤ Real.exp (E * t) * heatTrace U t := by
  by_cases h : U = ∅
  · simp [count, heatTrace, h]
  have hn := Set.ne_empty_iff_nonempty.mp h
  have hs := hasSum_heatTrace hd ho hn hv ht
  have he (k : ℕ) : -t * eigenvalue U k = -eigenvalue U k * t := by ring
  simp_rw [he] at hs
  rw [count, ite_eq_right h, heatTrace_eq_integral hd ho hv ht]
  exact (spectralCount_le_exp_mul_heatSum (eigenvalue_atTop hd ho hn hv) ht hs E).2

end HeatDomain
