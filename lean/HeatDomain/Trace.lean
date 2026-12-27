-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Integrate the increasing diagonal and recover the bounded-domain spectral expansion.
module
public import HeatDomain.Kernel
public import HeatDomain.Spectral

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

def diagonalIntegral (U : Set (Space d)) (t : ℝ) := ∫ x in U, kernel U t x x

theorem measurable_diag (ho : IsOpen U) (ht : 0 < t) :
    Measurable (fun x => kernel U t x x) :=
  measurable_of_tendsto_metrizable (fun n => stage_measurable_diag (sectionAt U n) ht)
    (tendsto_pi_nhds.mpr fun x => tendsto_kernel ho t x x)

theorem integrable_diag (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    IntegrableOn (fun x => kernel U t x x) U := by
  refine (integrableOn_const (C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) hv).mono'
    (measurable_diag ho ht).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _ _)]
  exact kernel_le_peak U ht x x

theorem diagonalIntegral_le (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    diagonalIntegral U t ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (volume U).toReal := by
  have hi := integral_mono (integrable_diag ho hv ht)
    (integrableOn_const (C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) hv)
    (fun x => kernel_le_peak U ht x x)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm] at hi
  exact hi

theorem diagonalIntegral_nonneg (U : Set (Space d)) (t : ℝ) : 0 ≤ diagonalIntegral U t :=
  integral_nonneg fun _ => kernel_nonneg _ _ _ _

theorem diagonalIntegral_mono (hu : IsOpen U) (hv : IsOpen V) (hvol : volume V ≠ ⊤)
    (h : U ⊆ V) (ht : 0 < t) : diagonalIntegral U t ≤ diagonalIntegral V t := by
  have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top hvol (measure_mono h)
  refine le_trans (integral_mono (integrable_diag hu hfin ht)
    ((integrable_diag hv hvol ht).mono_set h) (fun x => kernel_mono hv h t x x)) ?_
  exact setIntegral_mono_set (integrable_diag hv hvol ht)
    (Eventually.of_forall fun x => kernel_nonneg V t x x) (Eventually.of_forall fun _ hx => h hx)

theorem tendsto_diagonalIntegral (ho : IsOpen U) (hv : volume U ≠ ⊤) (ht : 0 < t) :
    Tendsto (fun n => diagonalIntegral (sectionAt U n) t) atTop (𝓝 (diagonalIntegral U t)) := by
  have he (n : ℕ) : diagonalIntegral (sectionAt U n) t =
      ∫ x in U, stage (sectionAt U n) t x x := by
    unfold diagonalIntegral
    simp_rw [kernel_of_bounded (section_open ho n) (section_bounded U n)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => stage_supported (fun h => hx h.1))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => stage_supported (U := sectionAt U n) (fun h => hx h.1.1))).symm
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun x => kernel U t x x)
    (fun n => (stage_measurable_diag (sectionAt U n) ht).aestronglyMeasurable)
    (integrable_diag ho hv ht) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => tendsto_kernel ho t x x)
  rw [Real.norm_eq_abs, abs_of_nonneg (stage_nonneg _ _ _ _)]
  exact stage_le_kernel _ _ _ _ _

theorem kernel_eq_domain (h : RegularData U) (t : ℝ) (x y : Space d) :
    kernel U t x y = domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact x y t :=
  (kernel_of_bounded h.isOpen h.bounded t x y).trans (stage_eq h _ _ _)

theorem bounded_spectrum (h : RegularData U) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume (𝓡 d) (Space d)).restrict U)))
      (eig : ℕ → ℝ) (u : ℕ → DomainH10 (𝓡 d) h.opens),
      Monotone eig ∧ (∀ k, 0 ≤ eig k) ∧ Tendsto eig atTop atTop ∧
      (∀ k, DomainH10.toLpRestrict (𝓡 d) h.opens (u k) = b k) ∧
      (∀ k v, DomainH10.dirichletForm (u k) v =
        eig k * ⟪b k, DomainH10.toLpRestrict (𝓡 d) h.opens v⟫_ℝ) ∧
      (∀ {s : ℝ}, 0 ≤ s → ∀ k,
        dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact s (b k) =
          Real.exp (-eig k * s) • b k) ∧
      ∀ {t : ℝ}, 0 < t → HasSum (fun k => Real.exp (-t * eig k)) (diagonalIntegral U t) := by
  obtain ⟨b, eig, u, hm, hn, htop, hj, he, hp, ht⟩ :=
    exists_domainHeatTrace_and_counting (𝓡 d) h.rank h.opens h.nonempty h.compact
  refine ⟨b, eig, u, hm, hn, htop, hj, he, hp, ?_⟩
  intro t ht'
  have hd := integrable_diag h.isOpen h.bounded.measure_lt_top.ne ht'
  have hvol := flat_volume d
  have hdi : IntegrableOn (fun x => domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty
      h.compact x x t) U (riemannianVolume (𝓡 d) (Space d)) := by
    rw [hvol]
    simpa only [kernel_eq_domain h] using hd
  obtain ⟨hs, heq, _⟩ := ht ht' hdi
  have hexp (k : ℕ) : -t * eig k = -eig k * t := by ring
  simp_rw [hexp]
  unfold diagonalIntegral
  simp_rw [kernel_eq_domain h]
  rw [← hvol]
  erw [heq]
  exact hs.hasSum

end HeatDomain
