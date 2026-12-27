-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Exhaust an arbitrary open set by bounded sections using ambient Gaussian control.
module
public import HeatDomain.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

def sectionAt (U : Set (Space d)) (n : ℕ) := U ∩ Metric.ball 0 (n : ℝ)

theorem section_open (ho : IsOpen U) (n : ℕ) : IsOpen (sectionAt U n) :=
  ho.inter Metric.isOpen_ball

theorem section_bounded (U : Set (Space d)) (n : ℕ) : IsBounded (sectionAt U n) :=
  Metric.isBounded_ball.subset Set.inter_subset_right

theorem section_mono (U : Set (Space d)) : Monotone (sectionAt U) :=
  fun _ _ h => Set.inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.mpr h))

theorem section_covers (hb : IsBounded U) : ∃ n, sectionAt U n = U := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Space d)).mp hb
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, Set.inter_eq_self_of_subset_left (hr.trans (Metric.ball_subset_ball hn.le))⟩

/-- Minimal kernel along the intersections with the concentric balls of integer radii.
It is zero for empty sections or nonpositive time. Use in positive dimension on open sets. -/
def kernel (U : Set (Space d)) (t : ℝ) (x y : Space d) : ℝ :=
  ⨆ n : ℕ, stage (sectionAt U n) t x y

theorem kernel_nonneg (U : Set (Space d)) (t : ℝ) (x y : Space d) :
    0 ≤ kernel U t x y :=
  Real.iSup_nonneg fun _ => stage_nonneg _ _ _ _

theorem kernel_symm (U : Set (Space d)) (t : ℝ) (x y : Space d) :
    kernel U t x y = kernel U t y x :=
  congrArg iSup (funext fun _ => stage_symm _ _ _ _)

theorem kernel_supported (hxy : ¬ (x ∈ U ∧ y ∈ U ∧ 0 < t)) : kernel U t x y = 0 := by
  refine le_antisymm (ciSup_le fun n => ?_) (kernel_nonneg _ _ _ _)
  exact (stage_supported (U := sectionAt U n) (fun h => hxy ⟨h.1.1, h.2.1.1, h.2.2⟩)).le

theorem stages_bdd (U : Set (Space d)) (t : ℝ) (x y : Space d) :
    BddAbove (Set.range fun n => stage (sectionAt U n) t x y) := by
  by_cases ht : 0 < t
  · exact ⟨heatKernel t (x - y), by rintro _ ⟨n, rfl⟩; exact stage_gaussian _ ht x y⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (stage_supported (fun h => ht h.2.2)).le

theorem stage_le_kernel (U : Set (Space d)) (t : ℝ) (x y : Space d) (n : ℕ) :
    stage (sectionAt U n) t x y ≤ kernel U t x y := le_ciSup (stages_bdd U t x y) n

theorem kernel_of_bounded (ho : IsOpen U) (hb : IsBounded U) (t : ℝ) (x y : Space d) :
    kernel U t x y = stage U t x y := by
  refine le_antisymm (ciSup_le fun _ => stage_mono ho hb Set.inter_subset_left t x y) ?_
  obtain ⟨n, hn⟩ := section_covers hb
  simpa only [hn] using stage_le_kernel U t x y n

theorem kernel_mono (ho : IsOpen V) (hUV : U ⊆ V) (t : ℝ) (x y : Space d) :
    kernel U t x y ≤ kernel V t x y := by
  refine ciSup_le fun n => le_trans ?_ (stage_le_kernel V t x y n)
  exact stage_mono (U := sectionAt U n) (section_open ho n) (section_bounded _ _)
    (fun _ hx => ⟨hUV hx.1, hx.2⟩) t x y

theorem kernel_diag_pos (hd : 1 ≤ d) (ho : IsOpen U) (hx : x ∈ U) (ht : 0 < t) :
    0 < kernel U t x x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
  have hx' : x ∈ sectionAt U n := ⟨hx, hn⟩
  have h : RegularData (sectionAt U n) := ⟨hd, section_open ho n, section_bounded U n, x, hx'⟩
  refine lt_of_lt_of_le ?_ (stage_le_kernel U t x x n)
  rw [stage_eq h]
  exact domainHeatKernel_diag_pos (𝓡 d) h.rank h.opens h.nonempty h.compact hx' ht

theorem kernel_le_free (U : Set (Space d)) (ht : 0 < t) (x y : Space d) :
    kernel U t x y ≤ heatKernel t (x - y) :=
  ciSup_le fun _ => stage_gaussian _ ht x y

theorem kernel_gaussian (U : Set (Space d)) (ht : 0 < t) (x y : Space d) :
    kernel U t x y ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - y‖ ^ 2 / (4 * t)) := by
  simpa only [heatKernel_apply, Space, finrank_euclideanSpace_fin] using kernel_le_free U ht x y

theorem kernel_le_peak (U : Set (Space d)) (ht : 0 < t) (x y : Space d) :
    kernel U t x y ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  refine (kernel_le_free U ht x y).trans ?_
  simpa only [Space, finrank_euclideanSpace_fin] using heatKernel_le ht (x - y)

theorem tendsto_kernel (ho : IsOpen U) (t : ℝ) (x y : Space d) :
    Tendsto (fun n => stage (sectionAt U n) t x y) atTop (𝓝 (kernel U t x y)) :=
  tendsto_atTop_ciSup (fun _ j hij => stage_mono (section_open ho j) (section_bounded U j)
    (section_mono U hij) t x y) (stages_bdd _ _ _ _)

theorem free_integrable (ht : 0 < t) (x : Space d) :
    Integrable (fun y => heatKernel t (x - y)) :=
  (volume.measurePreserving_sub_left x).integrable_comp_of_integrable (integrable_heatKernel ht)

theorem kernel_integrable (ho : IsOpen U) (ht : 0 < t) (x : Space d) :
    Integrable (kernel U t x) := by
  refine (free_integrable ht x).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (stage_integrable (sectionAt U n) t x).aestronglyMeasurable)
      (Eventually.of_forall fun y => tendsto_kernel ho t x y)
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _ _)]
  exact kernel_le_free U ht x y

theorem kernel_mass_le_one (ho : IsOpen U) (ht : 0 < t) (x : Space d) :
    (∫ y in U, kernel U t x y) ≤ 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => kernel_supported (fun h => hy h.2.1))]
  refine (integral_mono (kernel_integrable ho ht x) (free_integrable ht x)
    (kernel_le_free U ht x)).trans ?_
  rw [integral_sub_left_eq_self, integral_heatKernel ht]

theorem kernel_compose (ho : IsOpen U) (hs : 0 < s) (ht : 0 < t) (x z : Space d) :
    kernel U (s + t) x z = ∫ y in U, kernel U s x y * kernel U t y z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [kernel_supported (fun h => hy h.2.1), zero_mul])]
  let C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  let f : ℕ → Space d → ℝ := fun n y => stage (sectionAt U n) s x y * stage (sectionAt U n) t y z
  have hm (n : ℕ) : AEStronglyMeasurable (f n) := by
    have hi := (stage_integrable (sectionAt U n) s x).aestronglyMeasurable.mul
      (stage_integrable (sectionAt U n) t z).aestronglyMeasurable
    have he : f n = fun y => stage (sectionAt U n) s x y * stage (sectionAt U n) t z y :=
      funext fun y => congrArg (stage (sectionAt U n) s x y * ·) (stage_symm _ _ _ _)
    rw [he]
    exact hi
  have hb (n : ℕ) : ∀ᵐ y, ‖f n y‖ ≤ heatKernel s (x - y) * C := by
    refine Eventually.of_forall fun y => ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stage_nonneg _ _ _ _) (stage_nonneg _ _ _ _))]
    exact mul_le_mul (stage_gaussian _ hs x y)
      ((stage_le_kernel U t y z n).trans (kernel_le_peak U ht y z))
      (stage_nonneg _ _ _ _) (heatKernel_pos hs _).le
  have hi := tendsto_integral_of_dominated_convergence (fun y => heatKernel s (x - y) * C)
    hm ((free_integrable hs x).mul_const C) hb
    (f := fun y => kernel U s x y * kernel U t y z)
    (Eventually.of_forall fun y => (tendsto_kernel ho s x y).mul (tendsto_kernel ho t y z))
  have he : (fun n => ∫ y, f n y) = fun n => stage (sectionAt U n) (s+t) x z :=
    funext fun n => stage_compose _ hs ht x z
  rw [he] at hi
  exact tendsto_nhds_unique (tendsto_kernel ho _ _ _) hi

end HeatDomain
