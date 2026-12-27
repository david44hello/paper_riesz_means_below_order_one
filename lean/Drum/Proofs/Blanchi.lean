-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.AxialApply
public import Drum.Proofs.AxialAverage
public import Drum.Proofs.AxialSystem
public import Drum.Proofs.AxialMesh
public import Drum.Proofs.ChordAverageMeasure
public import Drum.Proofs.AxialFinite
public import Drum.Proofs.PowerRanksReferences

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical Axial
namespace Blanchi

/-! Blanchi, Proposition 5 and Theorem 1, specialized to the optimizing
multiplier. We work on the finite grid from Axial.mesh. With the witness
a times the midpoint, the phase action tests the multiplier directly.
This avoids taking an inverse on the edge of the frequency ball or
approximating the kernel by a finite sum of plane waves. -/

variable {d n m : ℕ} {U : Set (Euc d)} {a ρ : ℝ}

/-- Evaluate a finite orthonormal family on one frequency using the
plane wave restricted to the section. The complex Bessel inequality is
applicable because the original scalar products are real. -/
theorem section_bessel (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {f : Fin m → RealSpace d} (hf : Orthonormal ℝ f)
    (hs : ∀ i, (sectionMask U ho.measurableSet).M (f i) = f i) :
    ∀ᵐ p ∂volume, (∑ i, ‖hat d (f i) p‖ ^ 2) ≤ vol U := by
  have hw (i : Fin m) : ∀ᵐ p ∂volume, hat d (f i) p =
      𝓕 (U.indicator ((f i : CSpace d) : Euc d → ℂ)) p := by
    have h := fourier_raw (restrict_int ho hb (f i)) (restrict_eq ho.measurableSet (f i))
    change (hat d ((sectionMask U ho.measurableSet).M (f i)) : Euc d → ℂ) =ᵐ[volume] _ at h
    rw [hs i] at h
    exact h
  filter_upwards [ae_all_iff.mpr hw] with p hp
  let h := (wave_data ho hb p).2
  let z := h.toLp (wave U p)
  have hz : (z : Euc d → ℂ) =ᵐ[volume] wave U p := h.coeFn_toLp
  have hn : ‖z‖ ^ 2 = vol U := by
    rw [← pow_eq, show (∫ x, ‖z x‖^2) = ∫ x, U.indicator (fun _ => (1:ℝ)) x from ?_,
      integral_indicator ho.measurableSet,setIntegral_const,Measure.real,smul_eq_mul,mul_one,vol]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases hu : x ∈ U <;> simp [hx,wave_norm,ind,hu]
  have he (i : Fin m) : hat d (f i) p = inner ℂ z (f i : CSpace d) := by
    rw [hp i,Real.fourier_eq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx,wave_pair]
  simp_rw [he,← hn]
  exact complex_bessel (realSpace d).subtype real_inner (SpectrumData.short_of_orth hf) z

/-- The normalized square root of the multiplier. Normalization keeps
the symbol contractive, as required by the real Fourier multiplier API. -/
def root (d : ℕ) (a : ℝ) : Symbol d where
  a p := √(1 - ‖rad p‖^2 / (1+a^2))
  meas := by unfold rad; fun_prop
  even p := by simp [rad]
  small p := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by
      rw [one_pow]
      exact sub_le_self _ (by positivity)⟩

def coeff (a : ℝ) := (1+a^2)/(2*a)

/-- The first term has Fourier symbol
`max (1+a²-‖2πp‖²) 0 / (2a)`. The second makes the form positive definite. -/
def form (d : ℕ) (a ρ : ℝ) : LinearMap.BilinForm ℝ (RealSpace d) :=
  let S := (root d a).op
  coeff a • LinearMap.compl₂ ((innerₗ (RealSpace d)).comp S) S +
    ρ • innerₗ (RealSpace d)

theorem form_eval (u v : RealSpace d) :
    form d a ρ u v = coeff a * ⟪(root d a).op u,(root d a).op v⟫ + ρ * ⟪u,v⟫ := rfl

theorem form_diag (u : RealSpace d) :
    form d a ρ u u = coeff a * ‖(root d a).op u‖^2 + ρ * ‖u‖^2 := by
  rw [form_eval, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem form_pos (ha : 0 < a) (hρ : 0 < ρ) (u : RealSpace d) (hu : u ≠ 0) :
    0 < form d a ρ u u := by
  rw [form_diag,coeff]
  have := norm_pos_iff.mpr hu
  positivity


def rate (d : ℕ) (a : ℝ) := coeff a * ∫ p, (root d a).a p ^ 2

theorem rate_nonneg (d : ℕ) (ha : 0 < a) : 0 ≤ rate d a :=
  mul_nonneg (by unfold coeff; positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- The complete radial mass follows by scaling the chord integral.
The Fourier transform in Lean uses cycles per unit length. -/
theorem root_integral (d : ℕ) (a : ℝ) :
    (∫ p, (root d a).a p ^ 2) = (√(1+a^2) / (2*π)) ^ d * ChordAverage.mass d := by
  let r := 2*π / √(1+a^2)
  have hr : 0 < r := by unfold r; positivity
  have he (p : Euc d) : (root d a).a p = ChordAverage.h (r • p) := by
    change √(1 - ‖rad p‖^2 / (1+a^2)) = √(1 - ‖r • p‖^2)
    rw [rad,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs]
    unfold r
    rw [div_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div]
  have hbase : (∫ p : Euc d, ChordAverage.h p ^ 2) = ChordAverage.mass d := by
    rw [ChordAverage.mass,← integral_indicator (ChordAverage.base_meas d)]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ ChordAverage.base d
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp,ChordAverage.hzero hp,zero_pow (by decide)]
  simp_rw [he]
  rw [Measure.integral_comp_smul volume (fun p : Euc d => ChordAverage.h p ^ 2) r,
    finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos hr _)),
    smul_eq_mul,hbase,← inv_pow,show r⁻¹ = √(1+a^2)/(2*π) from inv_div _ _]

theorem root_integrable (d : ℕ) (a : ℝ) :
    Integrable (fun p => (root d a).a p ^ 2) := by
  apply Integrable.of_integral_ne_zero
  rw [root_integral]
  have := ChordAverage.mass_pos d
  positivity

theorem root_square (a : ℝ) (u : RealSpace d) :
    ∀ᵐ p ∂volume, ‖hat d ((root d a).op u) p‖^2 =
      (root d a).a p ^ 2 * ‖hat d u p‖^2 :=
  act_norm (A := (root d a).op) (a := (root d a).a) (u := u) ((root d a).formula u)

/-- Trace on a single section, with no variation in the choice of
the ambient multiplier between adjacent sections. -/
theorem trace_bound (ha : 0 < a) (hρ : 0 < ρ)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {X : Submodule ℝ (RealSpace d)} [FiniteDimensional ℝ X]
    (hs : ∀ u ∈ X, (sectionMask U ho.measurableSet).M u = u)
    {f : Fin m → RealSpace d} (hf : Orthonormal ℝ f) (hx : ∀ i, f i ∈ X) :
    ∑ i, form d a ρ (f i) (f i) ≤ rate d a * vol U + ρ * Module.finrank ℝ X := by
  have hi := section_bessel ho hb hf (fun i => hs (f i) (hx i))
  have ht : (∑ i, ‖(root d a).op (f i)‖^2) ≤ (∫ p, (root d a).a p ^ 2) * vol U := by
    simp_rw [← hat_mass]
    rw [← integral_finsetSum _ (fun i _ => pow_int _),← integral_mul_const]
    refine integral_mono_ae (integrable_finsetSum _ (fun _ _ => pow_int _))
      ((root_integrable d a).mul_const _) ?_
    filter_upwards [hi,ae_all_iff.mpr (fun i => root_square a (f i))] with p hp he
    simp only [he,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
  simp only [form_diag,Finset.sum_add_distrib,← Finset.mul_sum,rate,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ht (by unfold coeff; positivity)) ?_
  simp only [hf.1,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_frame hf hx)) hρ.le

theorem root_minorant (p : Euc d) (a : ℝ) :
    1 + a^2 - ‖rad p‖^2 ≤ (1+a^2) * (root d a).a p ^ 2 := by
  have h : 0 < 1 + a^2 := by positivity
  change _ ≤ _ * (√(1 - ‖rad p‖^2 / (1+a^2)))^2
  rw [Real.sq_sqrt']
  calc
    _ = (1+a^2) * (1 - ‖rad p‖^2 / (1+a^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) h.le

/-- Plancherel applied to the affine minorant of the positive part. -/
theorem root_energy (a : ℝ) {g : Euc d → ℝ} (hg : compactTest g) :
    (1+a^2) * mass g - energy g ≤ (1+a^2) * ‖(root d a).op (inj g hg)‖^2 := by
  rw [← inj_mass hg,← (inj_energy hg).2,← hat_mass,← hat_mass,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((pow_int _).const_mul _) (inj_energy hg).1]
  refine integral_mono_ae (((pow_int _).const_mul _).sub (inj_energy hg).1)
    ((pow_int _).const_mul _) ?_
  filter_upwards [root_square a (inj g hg)] with p hp
  rw [hp,← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (root_minorant p a) (sq_nonneg _)

theorem witness (ha : 0 < a) (hρ : 0 < ρ) {g : Euc d → ℝ} (hg : compactTest g) :
    mass g - energy g ≤ 2 * form d a ρ (inj g hg) (a • inj g hg) - ‖a • inj g hg‖^2 := by
  rw [map_smul,smul_eq_mul,form_diag,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hc : 2 * a * coeff a = 1 + a^2 := by unfold coeff; field_simp
  have hh := root_energy a hg
  rw [← inj_mass hg] at hh ⊢
  linarith only [hh,congrArg (fun c => c * ‖(root d a).op (inj g hg)‖^2) hc,
    mul_nonneg (mul_pos ha hρ).le (sq_nonneg ‖inj g hg‖)]

variable {h : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem cell_bound (ha : 0 < a) (hρ : 0 < ρ) (hh : 0 < h)
    {L : (Euc d → ℝ) →ₗ[ℝ] RealSpace d} (hL : ∀ g (hg : compactTest g), L g = inj g hg)
    {u v : Euc d → ℝ} (hu : compactTest u) (hv : compactTest v) :
    action h (form d a ρ) (0 : RealSpace d →ₗ[ℝ] RealSpace d) 0
      (L u) (L v) (a • mid (L u) (L v)) ≤ localQ h u v := by
  have hm : compactTest (mean u v) :=
    (testFunctions _).smul_mem _ ((testFunctions _).add_mem hu hv)
  have hd : compactTest (v-u) := (testFunctions _).sub_mem hv hu
  have he : mid (L u) (L v) = L (mean u v) := by rw [mid,mean,map_smul,map_add]
  simp only [action,he,LinearMap.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,localQ]
  rw [← map_sub,hL _ hd,inj_mass hd,hL _ hm]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (witness ha hρ hm) hh.le) _

/-- Use the two endpoint ranges for each cell. Their sum also contains
the dual witness, so there is no dimension cost beyond the regulator. -/
theorem grid (ha : 0 < a) (hh : 0 < h)
    {S : Fin n → Set (Euc d)} (ho : ∀ i, IsOpen (S i))
    (hb : ∀ i, Bornology.IsBounded (S i))
    (y : Fin (n+1) → V →ₗ[ℝ] (Euc d → ℝ))
    (hy : ∀ v, y 0 v = 0) (hy' : ∀ v, y (Fin.last n) v = 0)
    (hs : ∀ (i : Fin n) v, y i.castSucc v ∈ testFunctions (S i) ∧ y i.succ v ∈ testFunctions (S i))
    (hq : ∀ v : V, v ≠ 0 → (∑ i : Fin n, localQ h (y i.castSucc v) (y i.succ v)) < 0) :
    π * Module.finrank ℝ V ≤ ∑ i, h * (rate d a * vol (S i)) := by
  obtain ⟨L,hL⟩ := test_lift d
  let x := fun i => L.comp (y i)
  let X := fun i : Fin n => (x i.castSucc).range ⊔ (x i.succ).range
  have hfin (i : Fin n) : FiniteDimensional ℝ (X i) := by unfold X; infer_instance
  have hsup (i) : ∀ u ∈ X i, (sectionMask (S i) (ho i).measurableSet).M u = u := by
    intro u hu
    obtain ⟨_,⟨v,rfl⟩,_,⟨v',rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
    simp only [x,LinearMap.comp_apply,map_add,hL _ (compact_of_mem (hs i v).1),
      hL _ (compact_of_mem (hs i v').2)]
    exact congrArg₂ (· + ·) (mask_on_test (ho i) (hs i v).1 (compact_of_mem (hs i v).1))
      (mask_on_test (ho i) (hs i v').2 (compact_of_mem (hs i v').2))
  let w := fun i : Fin n => a • center (x i.castSucc) (x i.succ)
  let Z : Fin n → RealSpace d →ₗ[ℝ] RealSpace d := fun _ => 0
  let price := fun ρ i => rate d a * vol (S i) + ρ * (Module.finrank ℝ (X i) : ℝ)
  let cost := fun ρ : ℝ => ∑ i, h * (price ρ i + 0)
  have reg (ρ : ℝ) (hρ : 0 < ρ) : π * Module.finrank ℝ V ≤ cost ρ := by
    refine Flow.finite_phase h hh (form d a ρ) ?_ (form_pos ha hρ)
      X hfin Z Z (price ρ) (fun _ => 0) ?_ ?_ x w ?_ ?_ ?_ ?_
    · intro u v
      rw [form_eval,form_eval,real_inner_comm u,real_inner_comm ((root d a).op u)]
    · intro i m f hf hx
      exact trace_bound ha hρ (ho i) (hb i) (X := X i) (hsup i) hf hx
    · intros; simp [Z]
    · ext v; simp [x,hy]
    · ext v; simp [x,hy']
    · intro i v
      have hl : x i.castSucc v ∈ X i := Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
      have hr : x i.succ v ∈ X i := Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
      exact ⟨hl,hr,(X i).smul_mem a ((X i).smul_mem (1/2:ℝ) ((X i).add_mem hl hr))⟩
    · intro v hv
      exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
        cell_bound ha hρ hh hL (compact_of_mem (hs i v).1) (compact_of_mem (hs i v).2)) (hq v hv)
  have hc : Continuous cost := by unfold cost price; fun_prop
  have he : π * Module.finrank ℝ V ≤ cost 0 := by
    refine ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact reg ρ hρ
  simpa [cost,price] using he

theorem bounded_trials (ha : 0 < a) (hd : 2 ≤ d) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) {W : TrialSpace d} (hdim : 0 < Module.finrank ℝ W)
    (hW : W ≤ testFunctions U) (hneg : Strict W) :
    π * Module.finrank ℝ W ≤ rate (d-1) a * vol U := by
  have hfd := Module.finite_of_finrank_pos hdim
  let e : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
  obtain ⟨R,_⟩ := direction hd (show ‖e‖ = 1 by simp [e])
  obtain ⟨M⟩ := mesh hd R U ho hb W hdim hW hneg
  obtain ⟨hi,he⟩ := slice_volume R ho hb
  obtain ⟨t,ht,hbnd⟩ := sample_all hi (fun _ => ENNReal.toReal_nonneg) M.a M.pos M.n
  let y := fun i : Fin (M.n+1) => (slice R (tick M.a M.h i)).comp W.subtype
  have hq := grid ha M.pos (S := fun i => sectionAt R U (t i))
    (fun i => open_section R ho _) (fun i => bounded_section R hb _) y M.first M.last
    (fun i => M.margin i _ (ht i)) M.strict
  rw [he] at hbnd
  refine hq.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hbnd (rate_nonneg (d-1) ha)))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

/-- The value of b in Proposition 5, with n transverse dimensions. -/
theorem rate_formula (n : ℕ) (ha : 0 < a) :
    rate n a = unitBallVol n * (√(1+a^2)) ^ (n+2) /
      ((2*π)^n * ((n:ℝ)+2) * a) := by
  rw [rate,coeff,root_integral,ChordAverage.mass_eq,div_pow,pow_add,
    Real.sq_sqrt (by positivity)]
  change _ * (_ * (2 * unitBallVol n / _)) = _
  field_simp

def optimal (d : ℕ) : ℝ := (√(d:ℝ))⁻¹

theorem optimal_pos (hd : 2 ≤ d) : 0 < optimal d := by
  have : 0 < d := by omega
  unfold optimal
  positivity

theorem root_factor (hd : 2 ≤ d) :
    ((d:ℝ) / (d+1)) ^ (((d:ℝ)+1)/2) =
      ((√(1 + optimal d ^ 2)) ^ (d+1))⁻¹ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : (d:ℝ) / (d+1) = (1 + optimal d ^ 2)⁻¹ := by
    rw [optimal,inv_pow,Real.sq_sqrt hd'.le]
    field_simp
  rw [he,Real.inv_rpow (by positivity),Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity),Nat.cast_add,Nat.cast_one,
    show (1:ℝ)/2 * (d+1) = (d+1)/2 by ring]

theorem rank_factor_pos (hd : 2 ≤ d) : 0 < PowerRanks.blanchiR d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < unitBallVol d := ChordAverage.base_pos d
  have hb' : 0 < unitBallVol (d-1) := ChordAverage.base_pos (d-1)
  unfold PowerRanks.blanchiR
  positivity

theorem calibrated (hd : 2 ≤ d) :
    PowerRanks.blanchiR d * rate (d-1) (optimal d) = π * weylConst 0 d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < unitBallVol (d-1) := ChordAverage.base_pos (d-1)
  have he : (2*π)^d = (2*π)^(d-1) * (2*π) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [PowerRanks.blanchiR,rate_formula _ (optimal_pos hd),root_factor hd,weyl_ball hd,he,
    show d-1+2 = d+1 by omega, Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,
    show (d:ℝ)-1+2 = d+1 by ring]
  unfold optimal
  field_simp

/-- Exhaustion is needed only for a finite-dimensional smooth competitor.
A single ball covers the supports of all elements of a finite basis. -/
theorem trials (ha : 0 < a) (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {W : TrialSpace d} (hdim : 0 < Module.finrank ℝ W)
    (hW : W ≤ testFunctions U) (hneg : Strict W) :
    π * Module.finrank ℝ W ≤ rate (d-1) a * vol U := by
  obtain ⟨K,hK,hKU,hWK⟩ := compact_trials hW hdim
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball (0 : Euc d)
  let S := U ∩ Metric.ball 0 r
  have hs : K ⊆ S := subset_inter hKU hr
  have hWS : W ≤ testFunctions S :=
    fun v hv => ⟨(hWK hv).1,(hWK hv).2.1,(hWK hv).2.2.trans hs⟩
  have hv : vol S ≤ vol U :=
    ENNReal.toReal_mono hU.2.2.ne (measure_mono inter_subset_left)
  exact (bounded_trials ha hd (hU.1.inter Metric.isOpen_ball)
    (Metric.isBounded_ball.subset inter_subset_right) hdim hWS hneg).trans
    (mul_le_mul_of_nonneg_left hv (rate_nonneg _ ha))

theorem unit_estimate (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {k : ℕ}
    (hk : dirichletEig0 U k < 1) :
    PowerRanks.blanchiR d * ↑(k+1 : ℕ) ≤ PowerRanks.M U := by
  obtain ⟨m,⟨W,hW,hf,hb⟩,hm⟩ := exists_lt_of_csInf_lt (competitors hd hU k) hk
  have hneg : Strict W := by
    intro u hu hn
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    have hsup : HasCompactSupport (fun x => (u x) ^ 2) :=
      (hW hu).2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hp : 0 < mass u :=
      ((hW hu).1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hsup (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
    exact (hb u hu).trans_lt (mul_lt_of_lt_one_left hp hm)
  have ht := trials (optimal_pos hd) hd hU (by omega) hW hneg
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [← hf, mul_left_comm π,PowerRanks.M,← mul_assoc π,← calibrated hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (rank_factor_pos hd).le

theorem count_rank (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {k : ℕ} {E : ℝ}
    (hE : 0 < E) (hk : dirichletEig0 U k < E) :
    PowerRanks.blanchiR d * ↑(k+1 : ℕ) ≤ PowerRanks.M U * E ^ ((d:ℝ)/2) := by
  have hr := Real.sqrt_pos.mpr hE
  have hlt : dirichletEig0 (dilateSet (√E) U) k < 1 := by
    rw [dirichletEig0_dilateSet hr,zpow_neg,zpow_ofNat,Real.sq_sqrt hE.le,
      inv_mul_lt_iff₀ hE,mul_one]
    exact hk
  have hv := unit_estimate hd (scaled hr hU) hlt
  rw [PowerRanks.M,vol_dilateSet hr U,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hE.le,
    show (1:ℝ)/2*d = d/2 by ring] at hv
  exact hv.trans_eq (by unfold PowerRanks.M; ring)

end Blanchi

/-- Blanchi, Theorem 1. Taking intermediate energies gives the closed
endpoint for each positive rank, including arbitrary multiplicity. -/
theorem blanchi_proof : PowerRanks.BlanchiRanks := by
  intro d hd U hU k hk
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hR := Blanchi.rank_factor_pos hd
  have hm := PowerRanks.M_pos hU
  have hp := PowerRanks.P_pos hU (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))
  by_contra! ht
  obtain ⟨E,hE,hE'⟩ := exists_between ht
  have hpos : 0 < E := (dirichletEig0_nonneg U (k-1)).trans_lt hE
  have hb := Blanchi.count_rank hd hU (k := k-1) hpos hE
  rw [Nat.sub_add_cancel hk] at hb
  have hl := Real.rpow_lt_rpow hpos.le hE' (show 0 < (d:ℝ)/2 by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hp.le,
    PowerRanks.P_inv hd hU (Nat.cast_nonneg k),← Real.rpow_mul hR.le,
    show 2 / (d:ℝ) * (d/2) = 1 by field_simp,Real.rpow_one] at hl
  rw [← mul_div_assoc,lt_div_iff₀ hm,mul_comm] at hl
  exact hl.not_ge hb

end Drum
end
