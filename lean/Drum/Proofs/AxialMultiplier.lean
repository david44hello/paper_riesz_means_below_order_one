-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialReal

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

open scoped ComplexConjugate

theorem hat_ext {u v : RealSpace d}
    (h : ((hat d u) : Euc d → ℂ) =ᵐ[volume] (hat d v)) : u = v :=
  hat_injective d (Lp.ext h)

def invC (f : Euc d → ℂ) (hf : MemLp f 2) : CSpace d := 𝓕⁻ (hf.toLp f)

theorem invC_hat (f : Euc d → ℂ) (hf : MemLp f 2) :
    ((𝓕 (invC f hf) : CSpace d) : Euc d → ℂ) =ᵐ[volume] f := by
  rw [invC,FourierInvPair.fourier_fourierInv_eq]
  exact hf.coeFn_toLp

theorem test_image {a : Euc d → ℝ} (he : ∀ p, a (-p) = a p)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions (Set.univ : Set (Euc d)))
    (hi : MemLp (fun p => (a p:ℂ)*hat d (inj v hv) p) 2) :
    ∃ w : RealSpace d, ∀ᵐ p ∂volume, hat d w p = (a p:ℂ)*hat d (inj v hv) p := by
  let f (p : Euc d) := (a p:ℂ)*hat d (inj v hv) p
  let u := invC f hi
  have hu : ((𝓕 u : CSpace d) : Euc d → ℂ) =ᵐ[volume]
      (fun p => (a p:ℂ)*𝓕 (fun x => (v x:ℂ)) p) := by
    filter_upwards [invC_hat f hi,inj_fourier hv] with p hp hvp
    rw [hp]; dsimp only [f]; rw [hvp]
  have hr : u ∈ realSpace d := real_of_transform hu (fun p => by
    rw [map_mul,Complex.conj_ofReal,conj_fourier,he])
  exact ⟨⟨u,hr⟩,invC_hat f hi⟩

theorem adj_ae {u v u' v' : CSpace d} (a : Euc d → ℝ)
    (hu : ∀ᵐ p ∂volume, u' p = (a p:ℂ) * u p) (hv : ∀ᵐ p ∂volume, v' p = (a p:ℂ) * v p) :
    inner ℂ u v' = inner ℂ u' v := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv] with p h1 h2
  simp [h1,h2]; ring

structure Symbol (d : ℕ) where
  a : Euc d → ℝ
  meas : Measurable a
  even : ∀ p, a (-p) = a p
  small : ∀ p, |a p| ≤ 1

namespace Symbol
variable (s : Symbol d)

theorem product (v : RealSpace d) :
    MemLp (fun p => (s.a p:ℂ)*hat d v p) 2 := by
  have hi := Lp.memLp (hat d v)
  refine hi.of_le ((Complex.continuous_ofReal.measurable.comp s.meas).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (s.small p)

theorem image (v : RealSpace d) :
    ∃ w : RealSpace d, ∀ᵐ p ∂volume, hat d w p = (s.a p:ℂ)*hat d v p := by
  let f (p : Euc d) := (s.a p:ℂ)*hat d v p
  let u := invC f (s.product v)
  have h : u ∈ realSpace d := by
    refine real_of_tests u fun g hg => ?_
    obtain ⟨w,hw⟩ := test_image s.even hg (s.product (inj g hg))
    have he : inner ℂ (inj g hg : CSpace d) u = (⟪w,v⟫ : ℂ) := by
      rw [← Lp.inner_fourier_eq]
      exact (adj_ae s.a hw (invC_hat f (s.product v))).trans (hat_inner w v)
    rw [he,Complex.conj_ofReal]
  exact ⟨⟨u,h⟩,invC_hat f (s.product v)⟩
end Symbol

def Acts (a : Euc d → ℝ) (A : RealSpace d →ₗ[ℝ] RealSpace d) (v : RealSpace d) :=
  ∀ᵐ p ∂volume, hat d (A v) p = (a p:ℂ)*hat d v p

theorem linear_action (a : Euc d → ℝ) (V : Submodule ℝ (RealSpace d))
    (h : ∀ v : V, ∃ w : RealSpace d, ∀ᵐ p ∂volume, hat d w p = (a p:ℂ) * hat d v.val p) :
    ∃ A : RealSpace d →ₗ[ℝ] RealSpace d, ∀ v ∈ V, Acts a A v := by
  choose f hf using h
  let T : V →ₗ[ℝ] RealSpace d := {
    toFun := f
    map_add' := fun x y => by
      apply hat_ext
      rw [map_add]
      filter_upwards [hf (x+y),hf x,hf y,Lp.coeFn_add (hat d (f x)) (hat d (f y)),
        Lp.coeFn_add (hat d x.val) (hat d y.val)] with p h1 h2 h3 h4 h5
      rw [h1,h4,Pi.add_apply,h2,h3,Submodule.coe_add,map_add,h5,Pi.add_apply,mul_add]
    map_smul' := fun c x => by
      change f (c • x) = c • f x
      apply hat_ext
      rw [map_smul]
      filter_upwards [hf (c • x),hf x,Lp.coeFn_smul c (hat d (f x)),
        Lp.coeFn_smul c (hat d x.val)] with p h1 h2 h3 h4
      rw [h1,h3,Pi.smul_apply,h2,SetLike.val_smul,map_smul,h4,Pi.smul_apply]
      simp [Complex.real_smul]; ring
  }
  obtain ⟨A,hA⟩ := T.exists_extend
  refine ⟨A, fun v hv => ?_⟩
  have he : A v = f ⟨v,hv⟩ := DFunLike.congr_fun hA ⟨v,hv⟩
  unfold Acts
  rw [he]
  exact hf ⟨v,hv⟩

namespace Symbol
variable (s : Symbol d)

def op : RealSpace d →ₗ[ℝ] RealSpace d :=
  Classical.choose (linear_action s.a ⊤ fun v => s.image v.val)

theorem formula (v : RealSpace d) : ∀ᵐ p ∂volume, hat d (s.op v) p = (s.a p:ℂ) * hat d v p :=
  Classical.choose_spec (linear_action s.a ⊤ fun u => s.image u.val) v (Submodule.mem_top)

theorem symmetric (u v : RealSpace d) : ⟪s.op u,v⟫ = ⟪u,s.op v⟫ := by
  apply Complex.ofReal_injective
  rw [← hat_inner,← hat_inner]
  exact (adj_ae _ (s.formula u) (s.formula v)).symm

end Symbol

end Axial
end Drum
end
