-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialModel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

theorem ball_split (R : Direction d) : unitBallVol d = 2 * J (d-1) := by
  let f := (Metric.ball (0:Euc d) 1).indicator (fun _ => (1:ℝ))
  have hi : Integrable f :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne).integrable_indicator
      measurableSet_ball
  have hp : Integrable (fun x => f (coords R x)) (volume.prod volume) :=
    ((coords_mp R).integrable_comp_emb (coords R).toHomeomorph.measurableEmbedding).mpr hi
  have he : unitBallVol d = ∫ x, f x := by
    unfold unitBallVol f
    rw [integral_indicator measurableSet_ball,setIntegral_const,Measure.real,smul_eq_mul,mul_one]
  rw [he,← (coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding f,
    integral_prod_symm _ hp,J,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let a := √(1 - ‖z‖^2)
  have heq (s : ℝ) : coords R (s,z) ∈ Metric.ball (0:Euc d) 1 ↔ s ∈ Ioo (-a) a := by
    rw [Metric.mem_ball,dist_zero_right,Set.mem_Ioo,← abs_lt,Real.lt_sqrt (abs_nonneg _),sq_abs]
    constructor <;> intro h <;> nlinarith [coords_norm R s z,norm_nonneg (coords R (s,z))]
  have hc : (fun s : ℝ => f (coords R (s,z))) = (Ioo (-a) a).indicator (fun _ => (1:ℝ)) :=
    funext fun s => by simp only [f,indicator,heq]
  dsimp only
  rw [hc,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (by unfold a; linarith [Real.sqrt_nonneg (1-‖z‖^2)] : 0 ≤ a- -a),smul_eq_mul]
  unfold a; ring

theorem weyl_ball (hd : 2 ≤ d) : unitBallVol d = (2*π)^d * weylConst 0 d := by
  have : NeZero d := ⟨by omega⟩
  have hg : 0 < Real.Gamma ((d:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
  unfold unitBallVol weylConst
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity),add_zero,Real.Gamma_one, add_comm 1 ((d:ℝ)/2)]
  have hc : (4*π)^((d:ℝ)/2) = (2*√π)^d := by
    rw [show (d:ℝ)/2 = (1:ℝ)/2*d by ring,Real.rpow_mul (by positivity), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hc, mul_pow, mul_pow]
  have hp : π^d = (√π)^d * (√π)^d := by
    rw [← mul_pow,← sq,Real.sq_sqrt Real.pi_pos.le]
  rw [hp]
  field_simp

theorem norm_constant (hd : 2 ≤ d) (R : Direction d) :
    J (d-1) = π * weylConst 0 d * (2*π)^(d-1) := by
  have h := (ball_split R).symm.trans (weyl_ball hd)
  rw [show (2*π)^d = (2*π)^(d-1)*(2*π) by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]] at h
  linarith

theorem ceI_rotate {m : ℕ} (R : Euc m ≃ₗᵢ[ℝ] Euc m) (z : Euc m)
    (s : Set (Euc m)) (hs : MeasurableSet s) (he : ∀ p, R p ∈ s ↔ p ∈ s) :
    ceI (R z) s = ceI z s := by
  rw [ceI_eq,ceI_eq,← integral_indicator hs,← integral_indicator hs]
  conv_lhs => rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Set.indicator,he,diff,radial,← map_add,R.norm_map]

theorem normalized (hd : 2 ≤ d) (z : Plane d) :
    ceWeight d ‖z‖ = ceW z / J (d-1) := by
  have hd' : 0 < d-1 := by omega
  let w : Plane d := EuclideanSpace.single ⟨0,hd'⟩ ‖z‖
  let R := (ℝ ∙ (w - z))ᗮ.reflection
  have he : R w = z := Submodule.reflection_sub (by simp [w])
  have hm : ceMinus z = ceMinus w := by
    rw [← he]; exact ceI_rotate R _ _ (measurableSet_lt continuous_norm.measurable measurable_const)
      (fun p => by simp)
  have hp : cePlus z = cePlus w := by
    rw [← he]; exact ceI_rotate R _ _ (measurableSet_lt measurable_const continuous_norm.measurable)
      (fun p => by simp)
  unfold ceWeight
  rw [dite_eq_left hd']
  change ceW w / J (d-1) = _
  rw [ceW,ceW,hm,hp]

theorem costI_int {m : ℕ} (hm : 1 ≤ m) {S : Set (Euc m)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (A : Set (Euc m)) :
    Integrable (fun ξ => ceI ((2*π) • ξ) A * ‖ceP S ξ‖^2) := by
  have hi := (cePlancherel ho.measurableSet hb.measure_lt_top).1
  have hc : Continuous (fun ξ : Euc m => ceI ((2*π) • ξ) A) :=
    (ceI_cont hm A).comp (by fun_prop)
  refine (hi.const_mul (cap m)).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  obtain ⟨h1,h2⟩ := ceI_bounds hm ((2*π) • ξ) A
  rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem density_normalized (hd : 2 ≤ d) (R : Direction d) {S : Set (Plane d)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    density d S = π * weylConst 0 d *
      (vol S + ∫ z, ceWeight d (2*π*‖z‖) * ‖ceP S z‖^2) := by
  have hn : 1 ≤ d-1 := by omega
  have hm : Integrable (fun ξ => ceMinus ((2*π) • ξ) * ‖ceP S ξ‖^2) :=
    costI_int hn ho hb _
  have hp : Integrable (fun ξ => cePlus ((2*π) • ξ) * ‖ceP S ξ‖^2) :=
    costI_int hn ho hb _
  rw [density,mul_add,add_assoc]
  apply congrArg (π * weylConst 0 d * vol S + ·)
  have hw := weylConst_pos (le_refl (0:ℝ)) d
  let c := ((2*π)^(d-1))⁻¹
  unfold costI
  rw [div_eq_mul_inv _ ((2*π)^(d-1)),div_eq_mul_inv _ ((2*π)^(d-1)),
    ← integral_mul_const,← integral_mul_const,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hm.mul_const c).const_mul _) ((hp.mul_const c).const_mul _),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have he : ceWeight d (2*π*‖ξ‖) = ceW ((2*π) • ξ) / J (d-1) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π)] using
      normalized hd ((2*π) • ξ)
  dsimp only
  rw [he,norm_constant hd R,ceW]
  unfold c
  field_simp

end Axial
end Drum
end
