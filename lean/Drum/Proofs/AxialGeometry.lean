-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialGrid
public import Drum.Proofs.AxialTransfer

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

abbrev Plane (d : ℕ) := Euc (d-1)
abbrev Split (d : ℕ) := WithLp 2 (ℝ × Plane d)
abbrev Direction (d : ℕ) := Split d ≃ₗᵢ[ℝ] Euc d

def coords (R : Direction d) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Plane d)).symm.trans
  R.toContinuousLinearEquiv

theorem coords_mp (R : Direction d) :
    MeasurePreserving (coords R) (volume.prod volume) volume :=
  R.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Plane d))

theorem coords_inner (R : Direction d) (s t : ℝ) (z p : Plane d) :
    ⟪coords R (s,z), coords R (t,p)⟫ = s*t + ⟪z,p⟫ := by
  change ⟪R (WithLp.toLp 2 (s,z)),R (WithLp.toLp 2 (t,p))⟫ = _
  rw [R.inner_map_map, WithLp.prod_inner_apply]
  simp [real_inner_comm s,Real.inner_apply,mul_comm]

theorem coords_norm (R : Direction d) (s : ℝ) (z : Plane d) :
    ‖coords R (s,z)‖^2 = s^2+‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,coords_inner,real_inner_self_eq_norm_sq,sq]; ring

theorem coords_ceR (R : Direction d) (s : ℝ) (z : Plane d) :
    ceR (coords R (1,0)) (coords R (s,z)) = 2 * π * ‖z‖ := by
  rw [ceR,coords_norm,coords_inner,inner_zero_right,mul_one,add_zero,add_sub_cancel_left,
    Real.sqrt_sq (norm_nonneg _)]

def sectionAt (R : Direction d) (U : Set (Euc d)) (t : ℝ) : Set (Plane d) :=
  {z | coords R (t,z) ∈ U}

theorem open_section (R : Direction d) (ho : IsOpen U) (t : ℝ) : IsOpen (sectionAt R U t) :=
  ho.preimage (show Continuous (fun z => coords R (t,z)) by fun_prop)

theorem section_le (R : Direction d) (t : ℝ) (z : Plane d) :
    ‖z‖ ≤ ‖coords R (t,z)‖ := by
  nlinarith [coords_norm R t z, norm_nonneg (coords R (t,z)),sq_nonneg t]

theorem bounded_section (R : Direction d) (hb : Bornology.IsBounded U) (t : ℝ) :
    Bornology.IsBounded (sectionAt R U t) := by
  obtain ⟨r,hr⟩ := hb.subset_ball (0 : Euc d)
  refine Metric.isBounded_ball.subset (t := Metric.ball (0 : Plane d) r) ?_
  intro z hz
  have h := hr hz
  simp only [Metric.mem_ball, dist_zero_right] at h ⊢
  exact (section_le _ _ _).trans_lt h

def slice (R : Direction d) (t : ℝ) : (Euc d → ℝ) →ₗ[ℝ] (Plane d → ℝ) where
  toFun v z := v (coords R (t,z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem direction (hd : 2 ≤ d) (he : ‖e‖ = 1) :
    ∃ R : Direction d, coords R (1,0) = e := by
  have hdim : Module.finrank ℝ (Split d) = d := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Plane d)).toLinearEquiv.finrank_eq,
      Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
    omega
  let A : Direction d := ((stdOrthonormalBasis ℝ (Split d)).reindex (finCongr hdim)).repr
  let z := coords A (1,0)
  have hz : ‖z‖ = ‖e‖ := by
    rw [he]
    have hh : ‖z‖^2 = 1 := by simp [z,coords_norm]
    nlinarith [norm_nonneg z]
  exact ⟨A.trans (ℝ ∙ (z-e))ᗮ.reflection, Submodule.reflection_sub hz⟩

/-- One representative per cell. The cost need only be integrable. -/
theorem sample {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioc a b, (b-a)*f t ≤ ∫ s in a..b, f s := by
  rw [intervalIntegral.integral_of_le hab.le]
  let c := (∫ s in Ioc a b, f s)/(b-a)
  have hi : IntegrableOn (fun _ => c) (Ioc a b) := integrableOn_const (by finiteness)
  by_contra! hn
  have hp : ∀ t ∈ Ioc a b, 0 < f t - c :=
    fun t ht => sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr hab)).mpr (by
      rw [mul_comm]; exact hn t ht))
  have ha : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t => f t - c :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hp t ht).le
  have hpos : 0 < ∫ t in Ioc a b, f t - c := by
    apply (integral_pos_iff_support_of_nonneg_ae ha (hf.integrableOn.sub hi)).mpr
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioc a b ⊆ Function.support (fun t => f t-c)
      from fun t ht => (hp t ht).ne'))
    rw [Measure.restrict_apply_self,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [integral_sub hf.integrableOn hi,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul,
    show (b-a)*c = _ from mul_div_cancel₀ _ (sub_pos.mpr hab).ne',sub_self] at hpos
  exact lt_irrefl _ hpos

def tick (a h : ℝ) (i : ℕ) := a + i*h
theorem tick_step (a h : ℝ) (k : ℕ) : tick a h (k+1) - tick a h k = h := by
  unfold tick; push_cast; ring

theorem sample_all {f : ℝ → ℝ} (hf : Integrable f) (hpos : ∀ t, 0 ≤ f t)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ t : Fin n → ℝ, (∀ i : Fin n, t i ∈ Ioc (tick a h i) (tick a h (i.val+1))) ∧
      (∑ i, h * f (t i)) ≤ ∫ s, f s := by
  have hlt (i : Fin n) : tick a h i < tick a h (i.val+1) :=
    sub_pos.mp ((tick_step a h i).symm ▸ hh)
  choose t ht hi using fun i : Fin n => sample hf (hlt i)
  refine ⟨t,ht,?_⟩
  have hle : tick a h 0 ≤ tick a h n := by simp [tick, mul_nonneg (Nat.cast_nonneg n) hh.le]
  calc
    _ ≤ ∑ i : Fin n, ∫ s in (tick a h i)..(tick a h (i.val+1)), f s := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [tick_step] using hi i
    _ = ∫ s in (tick a h 0)..(tick a h n), f s := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ s in (tick a h k)..(tick a h (k+1)), f s)]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k _ => hf.intervalIntegrable
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hle]
      exact setIntegral_le_integral hf (ae_of_all _ hpos)

end Axial
end Drum
end
