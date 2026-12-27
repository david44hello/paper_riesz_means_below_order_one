-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialRun

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
  {D : Form H} {x : V →ₗ[ℝ] H} {q : V → ℝ} {C : ℝ}

theorem Path.approx {m : ℕ} (L : Euc m →ₗ[ℝ] V) (hs : Sym D) (hp : Pos D)
    (h : Path D x q C) :
    ∃ (f : ℝ → V → ℝ) (r : V → ℝ), f 0 = q ∧
      (∀ ε, 0 < ε → Realized D x (f ε) r C ε) ∧
      Continuous (fun p : ℝ × Euc m => f p.1 (L p.2)) ∧ Continuous (fun u => r (L u)) ∧
      (∀ (ε a : ℝ) (v : V), f ε (a • v) = a^2 * f ε v) ∧
      ∀ (a : ℝ) (v : V), r (a • v) = a^2 * r v := by
  induction h with
  | zero =>
    refine ⟨fun _ _ => 0,fun _ => 0,rfl,fun ε _ => realized_zero D ε,
      continuous_const,continuous_const,?_,?_⟩ <;> simp
  | @push x q C old e he δ c hc ih =>
    obtain ⟨f,r,hf,hr,hfct,hrct,hfh,hrh⟩ := ih
    refine ⟨fun ε v => f ε v + pay D x e δ c (1+ε) v,fun v => r v + (δ v)^2,
      by simp [hf],fun ε hε => realized_push hs hp hε (hr ε hε) he δ hc,?_,?_,?_,?_⟩
    · have hδ : Continuous (fun u => δ (L u)) :=
        (δ.comp L).continuous_of_finiteDimensional
      have hl : Continuous (fun u => D e (x (L u))) :=
        ((D e).comp (x.comp L)).continuous_of_finiteDimensional
      exact hfct.add (((hδ.comp continuous_snd).pow 2).div_const c |>.sub
        (continuous_const.mul ((hl.comp continuous_snd).add
          (((continuous_const.add continuous_fst).mul (hδ.comp continuous_snd)).div_const 2) |>.pow 2)))
    · exact hrct.add ((δ.comp L).continuous_of_finiteDimensional.pow 2)
    · intro ε a v
      simp only [hfh,pay,map_smul,smul_eq_mul];ring
    · intro a v
      simp only [hrh,map_smul,smul_eq_mul];ring

theorem eventually_negative {m : ℕ} (F : ℝ → Euc m → ℝ)
    (hc : Continuous (Function.uncurry F))
    (h0 : ∀ u, u ≠ 0 → F 0 u < 0)
    (hhom : ∀ ε (a : ℝ) u, F ε (a • u) = a^2 * F ε u) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ u, u ≠ 0 → F ε u < 0 := by
  let K := ({0} : Set ℝ) ×ˢ Metric.sphere (0 : Euc m) 1
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_sphere _ _)
  have ho := isOpen_lt hc (continuous_const (y := (0:ℝ)))
  have hsub : K ⊆ {p | Function.uncurry F p < 0} := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have : t = 0 := ht
    subst t
    exact h0 x (by intro h; simp [h] at hx)
  obtain ⟨δ,hδ,hd⟩ := hK.exists_thickening_subset_open ho hsub
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with ε hε
  intro u hu
  have hn : ‖u‖⁻¹ • u ∈ Metric.sphere (0:Euc m) 1 := by simp [norm_smul,hu]
  have hnear : (ε,‖u‖⁻¹ • u) ∈ Metric.thickening δ K := by
    refine Metric.mem_thickening_iff.mpr ⟨(0,‖u‖⁻¹ • u),⟨rfl,hn⟩,?_⟩
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hε,hδ⟩
  have hlt : F ε (‖u‖⁻¹ • u) < 0 := hd hnear
  rw [hhom] at hlt
  exact neg_of_mul_neg_right hlt (sq_nonneg _)

theorem Path.estimate [FiniteDimensional ℝ V] (hs : Sym D) (hp : Pos D)
    (h : Path D (0 : V →ₗ[ℝ] H) q C) (hn : ∀ v, v ≠ 0 → q v < 0) :
    π * Module.finrank ℝ V ≤ C := by
  let L : Euc (Module.finrank ℝ V) ≃ₗ[ℝ] V :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin
  obtain ⟨f,r,h0,hr,hfct,hrct,hfh,hrh⟩ := h.approx L.toLinearMap hs hp
  have hlow (s : ℝ) : θ s * Module.finrank ℝ V ≤ C := by
    let F := fun ε u => f ε (L u) - s * (ε * r (L u))
    have hc : Continuous (Function.uncurry F) :=
      hfct.sub (continuous_const.mul (continuous_fst.mul (hrct.comp continuous_snd)))
    have he : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ u, u ≠ 0 → F ε u < 0 := by
      refine eventually_negative F hc ?_ ?_
      · intro u hu
        simpa [F,h0] using hn (L u) (by simpa using hu)
      · intro ε a u
        simp only [F,map_smul,hfh,hrh];ring
    have hl : Tendsto (fun ε : ℝ => (1+ε)*C) (𝓝[>] (0:ℝ)) (𝓝 C) := by
      simpa using (show Continuous (fun ε : ℝ => (1+ε)*C) by fun_prop).continuousWithinAt
        (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with ε hε hneg
    obtain ⟨W,hW,hM,hfin,P,X,T,_,_,ha,hb,hφ⟩ := hr ε hε
    refine le_trans (phase_lower (diagonal P) s T ?_) hφ
    intro v hv
    have ht := hneg (L.symm v) (by simpa using hv)
    rw [Negative,ha,hb]
    simpa [F,sub_neg] using ht
  have hl : Tendsto (fun t : ℝ => θ (-t) * Module.finrank ℝ V) atTop
      (𝓝 (π * Module.finrank ℝ V)) := by
    have hlim := ((tendsto_const_nhds (x := π/2)).add (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).mul_const
      (Module.finrank ℝ V : ℝ)
    simpa [θ,Real.arctan_neg,show π/2+π/2 = π by ring] using hlim
  exact le_of_tendsto hl (Eventually.of_forall fun t => hlow (-t))

end Flow

end Axial
end Drum
end
