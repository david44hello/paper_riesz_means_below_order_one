-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Prove monotone convergence for the volume recovered by variational minimization.
module
public import HeatDomain.Content

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}
open Set
variable {u : Space d → ℝ}

/-- The ambient variational functional, independent of the domain. -/
def testGain (s : ℝ) (u : Space d → ℝ) : ℝ :=
  2 * (∫ x, u x) - mass u - s * energy u

/-! ### Expansion of the variational cost -/

theorem cost_nonneg (U : Set (Space d)) (hs : 0 < s)
    (v : Space d → ℝ) : 0 ≤ cost U s v := by
  have he : 0 ≤ energy v :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hs.le he)

/-- A test function vanishes off its domain, so the nonconstant
part of the expanded square can be integrated on the whole space. -/
theorem testGain_eq_sub_cost (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (s : ℝ) (hu : u ∈ testFunctions U) :
    testGain s u = (volume U).toReal - cost U s u := by
  have hi : Integrable u :=
    hu.1.continuous.integrable_of_hasCompactSupport hu.2.1
  have hlin : Integrable (fun x => 2 * u x) :=
    hi.const_mul 2
  have hsq : Integrable (fun x => u x ^ 2) :=
    (hu.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hu.2.1.comp_left (g := fun t : ℝ => t ^ 2)
        (zero_pow two_ne_zero))

  have hzero (x : Space d) (hx : x ∉ U) :
      2 * u x - u x ^ 2 = 0 := by
    have hz : u x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hu.2.2 h)
    simp [hz]

  have hgain : (∫ x in U, 2 * u x - u x ^ 2) =
      2 * (∫ x, u x) - mass u := by
    unfold mass
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      integral_sub hlin hsq, integral_const_mul]

  have hexp : (∫ x in U, (1 - u x) ^ 2) =
      ∫ x in U, (1 - (2 * u x - u x ^ 2)) := by
    refine setIntegral_congr_fun ho.measurableSet fun x _ => ?_
    ring

  unfold testGain cost
  erw [hexp,
    integral_sub (integrableOn_const (C := (1 : ℝ)) hv)
      (hlin.sub hsq).integrableOn,
    hgain, setIntegral_const, smul_eq_mul, measureReal_def]
  ring

/-! ### The variational supremum -/

/-- The recovered volume is the least upper bound of the
ambient gains of admissible test functions. -/
theorem isLUB_testGain (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hs : 0 < s) :
    IsLUB (testGain s '' (testFunctions U : Set (Space d → ℝ)))
      (recovered U s) := by
  have hbd :
      BddBelow (cost U s '' (testFunctions U : Set (Space d → ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact cost_nonneg U hs v

  constructor
  · -- Every test gain is bounded above by the recovered volume.
    rintro _ ⟨v, hv', rfl⟩
    rw [testGain_eq_sub_cost ho hv s hv', recovered, loss]
    exact sub_le_sub_left (csInf_le hbd ⟨v, hv', rfl⟩) _

  · -- Every upper bound for the gains bounds the recovered volume.
    intro b hb
    rw [recovered, loss, sub_le_comm]
    refine le_csInf
      ⟨cost U s 0, 0, (testFunctions U).zero_mem, rfl⟩ ?_
    rintro _ ⟨v, hv', rfl⟩
    rw [sub_le_comm, vol, ← testGain_eq_sub_cost ho hv s hv']
    exact hb ⟨v, hv', rfl⟩

/-- Explicit supremum formulation of recovered volume. -/
theorem recovered_eq_sSup (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hs : 0 < s) :
    recovered U s =
      sSup (testGain s '' (testFunctions U : Set (Space d → ℝ))) := by
  have h := isLUB_testGain ho hv hs
  have hne :
      (testGain s '' (testFunctions U : Set (Space d → ℝ))).Nonempty :=
    ⟨_, 0, (testFunctions U).zero_mem, rfl⟩
  refine le_antisymm (h.2 ?_) (csSup_le hne fun _ ha => h.1 ha)
  intro a ha
  exact le_csSup ⟨recovered U s, h.1⟩ ha

theorem testGain_le_recovered (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hs : 0 < s) (hu : u ∈ testFunctions U) :
    testGain s u ≤ recovered U s :=
  (isLUB_testGain ho hv hs).1 ⟨u, hu, rfl⟩

/-- It suffices to bound the ambient functional on every test. -/
theorem recovered_le_of_testGain_le (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (hs : 0 < s) {b : ℝ}
    (hb : ∀ v ∈ testFunctions U, testGain s v ≤ b) :
    recovered U s ≤ b := by
  refine (isLUB_testGain ho hv hs).2 ?_
  rintro _ ⟨v, hv', rfl⟩
  exact hb v hv'

/-! ### Domain monotonicity -/

/-- Enlarging the domain increases recovered volume. -/
theorem recovered_mono (hU : IsOpen U) (hV : IsOpen V)
    (hv : volume V ≠ ⊤) (hUV : U ⊆ V) (hs : 0 < s) :
    recovered U s ≤ recovered V s := by
  have hfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top hv (measure_mono hUV)
  refine recovered_le_of_testGain_le hU hfin hs ?_
  intro v hmem
  exact testGain_le_recovered hV hv hs (testFunctions_mono hUV hmem)

theorem recovered_section_le (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hs : 0 < s) (n : ℕ) :
    recovered (sectionAt U n) s ≤ recovered U s :=
  recovered_mono (section_open ho n) ho hv Set.inter_subset_left hs

theorem monotone_recovered_sectionAt (ho : IsOpen U) (hs : 0 < s) :
    Monotone (fun n => recovered (sectionAt U n) s) := by
  intro i j hij
  have hj : volume (sectionAt U j) ≠ ⊤ :=
    (section_bounded U j).measure_lt_top.ne
  exact recovered_mono (section_open ho i) (section_open ho j)
    hj (section_mono U hij) hs

theorem recovered_sections_bddAbove (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (hs : 0 < s) :
    BddAbove (Set.range fun n => recovered (sectionAt U n) s) := by
  refine ⟨recovered U s, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact recovered_section_le ho hv hs n

/-! ### Exact exhaustion -/

/-- Every admissible test is supported in a sufficiently large
section. Its ambient gain is unchanged on that section. -/
theorem recovered_eq_iSup_sectionAt (ho : IsOpen U)
    (hv : volume U ≠ ⊤) (hs : 0 < s) :
    recovered U s = ⨆ n : ℕ, recovered (sectionAt U n) s := by
  have hb := recovered_sections_bddAbove ho hv hs
  refine le_antisymm ?_ (ciSup_le (recovered_section_le ho hv hs))
  refine recovered_le_of_testGain_le ho hv hs ?_
  intro v hmem
  obtain ⟨n, hn⟩ :=
    (eventually_mem_testFunctions_inter_ball hmem).exists
  have hn' : v ∈ testFunctions (sectionAt U n) := hn
  have hfin : volume (sectionAt U n) ≠ ⊤ :=
    (section_bounded U n).measure_lt_top.ne
  exact (testGain_le_recovered (section_open ho n) hfin hs hn').trans
    (le_ciSup hb n)

/-- Variational recovery commutes with exhaustion by bounded
concentric ball sections of a finite-volume open set. -/
theorem tendsto_recovered (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hs : 0 < s) :
    Tendsto (fun n => recovered (sectionAt U n) s)
      atTop (𝓝 (recovered U s)) := by
  rw [recovered_eq_iSup_sectionAt ho hv hs]
  exact tendsto_atTop_ciSup (monotone_recovered_sectionAt ho hs)
    (recovered_sections_bddAbove ho hv hs)


end HeatDomain
