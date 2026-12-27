-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialPhase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

section Bessel
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {m : ℕ}

/-- Real synthesis and complex coefficients. Real trial subspaces are
totally real for the complex inner product. Splitting coefficients costs
nothing in Bessel's inequality. -/
theorem complex_short (U : H →ₗ[ℝ] Z)
    (hu : ∀ x y, inner ℂ (U x) (U y) = (⟪x,y⟫:ℂ))
    {f : Fin m → H} (hf : Short f) (c : Fin m → ℂ) :
    ‖∑ i, c i • U (f i)‖^2 ≤ ∑ i, ‖c i‖^2 := by
  let a := ∑ i, (c i).re • f i
  let b := ∑ i, (c i).im • f i
  have he : ∑ i, c i • U (f i) = U a + Complex.I • U b := by
    unfold a b
    simp only [map_sum,map_smul,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,
      mul_comm Complex.I,Complex.re_add_im]
  have hi (x : H) : ‖U x‖^2 = ‖x‖^2 := by
    have h := hu x x
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]; exact h
  rw [he,norm_add_sq (𝕜 := ℂ),inner_smul_right,hu,norm_smul,Complex.norm_I,one_mul,hi,hi]
  have hre : (Complex.I * (⟪a,b⟫:ℂ)).re = 0 := by simp
  have hsum : (∑ i, ‖c i‖^2) = (∑ i, (c i).re^2) + ∑ i, (c i).im^2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Complex.sq_norm _).trans (by simp [Complex.normSq_apply,sq])
  rw [hsum]
  have ha : ‖a‖^2 ≤ ∑ i, (c i).re^2 := hf _
  have hb : ‖b‖^2 ≤ ∑ i, (c i).im^2 := hf _
  rw [show RCLike.re (Complex.I * (⟪a,b⟫:ℂ)) = 0 from hre]
  linarith

theorem complex_bessel (U : H →ₗ[ℝ] Z)
    (hu : ∀ x y, inner ℂ (U x) (U y) = (⟪x,y⟫:ℂ))
    {f : Fin m → H} (hf : Short f) (z : Z) :
    ∑ i, ‖inner ℂ z (U (f i))‖^2 ≤ ‖z‖^2 := by
  let c := fun i => inner ℂ (U (f i)) z
  have h := sq_nonneg ‖z - ∑ i, c i • U (f i)‖
  have he : inner ℂ z (∑ i, c i • U (f i)) = ∑ i, (‖c i‖:ℂ)^2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right,← inner_conj_symm]
    exact Complex.mul_conj' (c i)
  rw [norm_sub_sq (𝕜 := ℂ),he] at h
  have hc := complex_short U hu hf c
  have he' : (∑ i, (‖c i‖:ℂ)^2).re = ∑ i, ‖c i‖^2 := by
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hh : (∑ i, ‖inner ℂ z (U (f i))‖^2) = ∑ i, ‖c i‖^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm]
  rw [hh]
  rw [show RCLike.re (∑ i, (‖c i‖:ℂ)^2) = ∑ i, ‖c i‖^2 from he'] at h
  linarith

end Bessel

abbrev CSpace (n : ℕ) := Lp ℂ 2 (volume : Measure (Euc n))

theorem pow_int (u : CSpace d) : Integrable (fun p => ‖u p‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)

theorem pow_eq (u : CSpace d) : (∫ p, ‖u p‖^2) = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m : ℕ}

theorem point_bessel (U : H →ₗ[ℝ] CSpace d)
    (hu : ∀ x y, inner ℂ (U x) (U y) = (⟪x,y⟫:ℂ))
    {f : Fin m → H} (hf : Short f) {k : Euc d → ℂ}
    (hm : Measurable k) (hi : Integrable (fun p => ‖k p‖^2)) :
    (∑ i, ‖∫ p, k p * U (f i) p‖^2) ≤ ∫ p, ‖k p‖^2 := by
  let g := fun p => starRingEnd ℂ (k p)
  have hg : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm (by unfold g; fun_prop)]
    simpa [g] using hi
  let z : CSpace d := hg.toLp g
  have hz : z =ᵐ[volume] g := hg.coeFn_toLp
  have he (i) : (∫ p, k p * U (f i) p) = inner ℂ z (U (f i)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hz] with p hp
    simp [hp,g,mul_comm]
  have hnorm : (∫ p, ‖k p‖^2) = ‖z‖^2 := by
    rw [← pow_eq]
    refine integral_congr_ae ?_
    filter_upwards [hz] with p hp
    simp [hp,g]
  simp_rw [he,hnorm]
  exact complex_bessel U hu hf z

def massK (k : Euc d → Euc d → ℂ) := ∫ x : Euc d × Euc d, ‖k x.1 x.2‖^2 ∂volume.prod volume
def squareK (k : Euc d → Euc d → ℂ) := Measurable (Function.uncurry k) ∧
  Integrable (fun x : Euc d × Euc d => ‖k x.1 x.2‖^2)

theorem kernel_bound (U : H →ₗ[ℝ] CSpace d)
    (hu : ∀ x y, inner ℂ (U x) (U y) = (⟪x,y⟫:ℂ))
    {f : Fin m → H} (hf : Short f) {k : Euc d → Euc d → ℂ} (hi : squareK k)
    (g : Fin m → CSpace d)
    (he : ∀ i, ∀ᵐ q ∂volume, g i q = ∫ p, k q p * U (f i) p) :
    ∑ i, ‖g i‖^2 ≤ massK k := by
  have hp : Integrable (fun x : Euc d × Euc d => ‖k x.1 x.2‖^2) (volume.prod volume) := hi.2
  have hm (q : Euc d) : Measurable (k q) :=
    hi.1.comp (measurable_const.prodMk measurable_id)
  have hsum : Integrable (fun q => ∑ i, ‖g i q‖^2) :=
    integrable_finsetSum _ fun i _ => pow_int (g i)
  unfold massK
  simp_rw [← pow_eq]
  rw [← integral_finsetSum _ (fun i _ => pow_int (g i)),integral_prod _ hp]
  refine integral_mono_ae hsum hp.integral_prod_left ?_
  filter_upwards [hp.prod_right_ae,ae_all_iff.mpr he] with q hq hq'
  simp_rw [hq']
  exact point_bessel U hu hf (hm q) hq

end Axial
end Drum
end
