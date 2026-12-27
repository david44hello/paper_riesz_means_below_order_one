-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialBessel
public import Drum.Proofs.AxialFourier

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

open scoped ComplexConjugate

def realSpace (d : ℕ) : Submodule ℝ (CSpace d) where
  carrier := {u | ∀ᵐ x ∂volume, conj (u x) = u x}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with x hx
    rw [hx]; simp
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂volume, conj (u x) = u x at hu
    change ∀ᵐ x ∂volume, conj (v x) = v x at hv
    filter_upwards [hu,hv,Lp.coeFn_add u v] with x h1 h2 h3
    rw [h3,Pi.add_apply,map_add,h1,h2]
  smul_mem' := by
    intro c u hu
    change ∀ᵐ x ∂volume, conj (u x) = u x at hu
    filter_upwards [hu,Lp.coeFn_smul c u] with x h1 h2
    simp [h2,Complex.real_smul,h1]

abbrev RealSpace (d : ℕ) := ↥(realSpace d)

def hat (d : ℕ) : RealSpace d →ₗ[ℝ] CSpace d where
  toFun u := 𝓕 (u : CSpace d)
  map_add' u v := by simp [FourierAdd.fourier_add]
  map_smul' c u := by
    change 𝓕 (c • (u : CSpace d)) = c • 𝓕 (u : CSpace d)
    have hc (v : CSpace d) : c • v = (c : ℂ) • v := by
      exact (IsScalarTower.algebraMap_smul ℂ c v).symm
    rw [hc,hc,FourierSMul.fourier_smul]

theorem hat_injective (d : ℕ) : Function.Injective (hat d) := by
  intro x y h
  change 𝓕 (x : CSpace d) = 𝓕 (y : CSpace d) at h
  have h' := congrArg (fun z : CSpace d => 𝓕⁻ z) h
  simpa using (show (x : CSpace d) = (y : CSpace d) by simpa only [FourierPair.fourierInv_fourier_eq] using h')

theorem real_ae (u : RealSpace d) : ∀ᵐ x ∂volume, conj ((u : CSpace d) x) = (u : CSpace d) x :=
  u.property

theorem real_inner (u v : RealSpace d) : inner ℂ (u : CSpace d) (v : CSpace d) = (⟪u,v⟫:ℂ) := by
  change _ = ((inner ℝ (u : CSpace d) (v : CSpace d) : ℝ):ℂ)
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [real_ae u,real_ae v] with x hu hv
  have h1 : ((u : CSpace d) x).im = 0 := by
    have := congrArg Complex.im hu; simp at this; linarith
  have h2 : ((v : CSpace d) x).im = 0 := by
    have := congrArg Complex.im hv; simp at this; linarith
  rw [RCLike.inner_apply']
  rw [real_inner_eq_re_inner ℂ]
  apply Complex.ext <;> simp [h1,h2] <;> ring

theorem hat_inner (u v : RealSpace d) :
    inner ℂ (hat d u) (hat d v) = (⟪u,v⟫:ℂ) :=
  (Lp.inner_fourier_eq _ _).trans (real_inner u v)

theorem fourier_raw {v : CSpace d} {f : Euc d → ℂ} (hi : Integrable f)
    (he : (v : Euc d → ℂ) =ᵐ[volume] f) :
    ((𝓕 v : CSpace d) : Euc d → ℂ) =ᵐ[volume] 𝓕 f := by
  have hh : MemLp f 2 := MemLp.ae_eq he (Lp.memLp v)
  have hv : v = hh.toLp f := Lp.ext (he.trans hh.coeFn_toLp.symm)
  rw [hv]; exact lp_fourier_ae hi hh

def inj (g : Euc d → ℝ) (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) : RealSpace d := by
  let f := fun x => (g x : ℂ)
  have hf : MemLp f 2 :=
    (Complex.ofRealCLM.continuous.comp hg.1.continuous).memLp_of_hasCompactSupport
      (hg.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _))
  refine ⟨hf.toLp f, ?_⟩
  change ∀ᵐ x ∂volume, conj (hf.toLp f x) = hf.toLp f x
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx,f]

theorem inj_coe {g : Euc d → ℝ} (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) :
    ((inj g hg : CSpace d) : Euc d → ℂ) =ᵐ[volume] fun x => (g x : ℂ) := by
  have hf : MemLp (fun x => (g x : ℂ)) 2 :=
    (Complex.ofRealCLM.continuous.comp hg.1.continuous).memLp_of_hasCompactSupport
      (hg.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _))
  exact hf.coeFn_toLp

theorem inj_integrable {g : Euc d → ℝ} (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) :
    Integrable (fun x => (g x : ℂ)) :=
  (Complex.ofRealCLM.continuous.comp hg.1.continuous).integrable_of_hasCompactSupport
    (hg.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _))

theorem inj_fourier {g : Euc d → ℝ} (hg : g ∈ testFunctions (Set.univ : Set (Euc d))) :
    ((hat d (inj g hg)) : Euc d → ℂ) =ᵐ[volume] 𝓕 (fun x => (g x:ℂ)) :=
  fourier_raw (inj_integrable hg) (inj_coe hg)

theorem real_of_tests (u : CSpace d)
    (h : ∀ g (hg : g ∈ testFunctions (Set.univ : Set (Euc d))),
      conj (inner ℂ (inj g hg : CSpace d) u) = inner ℂ (inj g hg : CSpace d) u) :
    u ∈ realSpace d := by
  refine ae_eq_of_integral_contDiff_smul_eq
    (show LocallyIntegrable (fun x => conj (u x)) volume from
      (Lp.memLp u).star.locallyIntegrable one_le_two)
    ((Lp.memLp u).locallyIntegrable one_le_two) ?_
  intro g hg hs
  have hmem : g ∈ testFunctions (Set.univ : Set (Euc d)) := ⟨hg,hs,subset_univ _⟩
  have he : inner ℂ (inj g hmem : CSpace d) u = ∫ x, g x • u x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [inj_coe hmem] with x hx
    simp [hx,Complex.real_smul,mul_comm]
  have hc := h g hmem
  rw [he,← integral_conj] at hc
  simpa only [Complex.real_smul,smul_eq_mul,map_mul,Complex.conj_ofReal] using hc

theorem conj_fourier (g : Euc d → ℝ) (p : Euc d) :
    conj (𝓕 (fun x => (g x:ℂ)) p) = 𝓕 (fun x => (g x:ℂ)) (-p) := by
  rw [Real.fourier_eq,Real.fourier_eq,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Circle.smul_def,Real.fourierChar_apply,← Complex.exp_conj,map_ofNat]

/-- An explicitly given Hermitian Fourier representative determines a real vector. -/
theorem real_of_transform {u : CSpace d} {f : Euc d → ℂ}
    (he : ((𝓕 u : CSpace d) : Euc d → ℂ) =ᵐ[volume] f)
    (hf : ∀ p, conj (f p) = f (-p)) : u ∈ realSpace d := by
  refine real_of_tests u fun g hg => ?_
  let z := 𝓕 (fun x => (g x:ℂ))
  have h : inner ℂ (inj g hg : CSpace d) u = ∫ p, conj (z p)*f p := by
    rw [← Lp.inner_fourier_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [inj_fourier hg,he] with p hp hp'
    change inner ℂ (hat d (inj g hg) p) ((𝓕 u : CSpace d) p) = _
    rw [RCLike.inner_apply',hp,hp']
  rw [h,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [z]
  rw [map_mul,hf,conj_fourier,conj_fourier]

end Axial
end Drum
end
