-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.HeatGlobal
public import Drum.Proofs.HeatInitial
public import Drum.Proofs.SmallRanks
public import Drum.Proofs.RearrangeDefs

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical


namespace HeatCore
open Barrier HeatDomain TauCeti TauCeti.Manifold PaperLib.RiemannianGeometry
open scoped Manifold
variable {d : ℕ} {U : Set (Euc d)} {t : ℝ}

theorem compact_pairing (h : RegularData U) (ht : 0 < t)
    (v : Euc d → ℝ) (hv : tsupport v ⊆ U)
    (e : HilbertOn U) (he : (e : Space d → ℝ) =ᵐ[baseMeasure U] v) :
    ⟪dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact t e, e⟫ =
      l2Inner v (applyHeat (heatKernelRows d U) t v) := by
  let μ := riemannianVolume (𝓡 d) (Space d)
  erw [L2.inner_def]
  have hz (x) (hx : x ∉ U) : v x = 0 := by
    by_contra hne
    exact hx (hv (subset_tsupport _ (Function.mem_support.mpr hne)))
  unfold applyHeat l2Inner heatKernelRows
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun x hx => by rw [hz x hx, zero_mul] : ∀ x ∉ U, v x *
      (∫ y, v y * kernel U t x y) = 0)]
  have hm : volume = μ := (flat_volume d).symm
  rw [hm]
  refine integral_congr_ae ?_
  filter_upwards [he, dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel
    (𝓡 d) h.rank h.opens h.nonempty h.compact ht e] with x hx hx'
  erw [RCLike.inner_apply, conj_trivial, hx, hx']
  refine congrArg (v x * ·) ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun y hy => by rw [hz y hy, zero_mul] : ∀ y ∉ U, v y * kernel U t x y = 0)]
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  erw [hy, kernel_eq_domain h, mul_comm]


theorem compact_upper (h : RegularData U) (ht : 0 < t)
    {g : Euc d → ℝ} (hc : Continuous g) (hg : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    l2Inner g (applyHeat (heatKernelRows d U) t g) ≤
      Real.exp (-t * dirichletEig0 U 0) * Drum.mass g := by
  have hp : MemLp g 2 (baseMeasure U) := by
    unfold baseMeasure
    rw [flat_volume]
    exact (hc.memLp_of_hasCompactSupport hg).restrict _
  let e := hp.toLp g
  have he : (e : Space d → ℝ) =ᵐ[baseMeasure U] g := hp.coeFn_toLp
  have hem : ⟪e,e⟫ = Drum.mass g := by
    rw [L2.inner_def, Drum.mass]
    have hz (x) (hx : x ∉ U) : g x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun x hx => by rw [hz x hx]; norm_num : ∀ x ∉ U, g x ^ 2 = 0)]
    trans ∫ x in U, g x ^ 2 ∂riemannianVolume (𝓡 d) (Space d)
    · refine integral_congr_ae ?_
      filter_upwards [he] with x hx
      erw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [flat_volume]
  obtain ⟨b, eig, u, _, hm, hn, _, hj, hweak, hr, _⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  let w := dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact t e
  have hw (i : ℕ) : ⟪b i,w⟫ = Real.exp (-t*eig i) * ⟪b i,e⟫ := by
    unfold w
    erw [inner_eigenbasis_dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact
      b eig hn hr ht.le e i, show -eig i * t = -t * eig i by ring]
  have hv : dirichletEig0 U 0 = eig 0 := (identify h b eig u hm hj hweak 0).2
  rw [← compact_pairing h ht g hs e he, ← hem,hv]
  refine hasSum_le (fun i => ?_) (b.hasSum_inner_mul_inner w e)
    ((b.hasSum_inner_mul_inner e e).mul_left _)
  erw [real_inner_comm (b i) w, hw, real_inner_comm (b i) e, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm (Nat.zero_le i)) (by linarith)))
      (mul_self_nonneg _)

end HeatCore

end Drum
end
