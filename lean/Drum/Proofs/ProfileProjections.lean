-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.ProfileDefs
public import Drum.Proofs.ChordAverageMeasure
public import Drum.Proofs.MovingMoment

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

set_option autoImplicit false

namespace Profile

/-! ### Gaussian normalization and projections in A2

We use the change of variables on the positive half-line and the Gamma
integral, in the form already proved in `Moving.kernel_moment`. The
orthogonal coordinate split is the volume-preserving map constructed
in `ChordAverageMeasure`.

There are no additional geometric or probabilistic hypotheses.
Prepared by inspection for the Lean 4.37.1 build.
-/

/-- For an even function with nonzero half-line integral, integrability
of both pieces follows from the half-line integral itself. -/
private theorem prj_even_integral (F : ℝ → ℝ) (he : ∀ x, F (-x) = F x)
    (hn : (∫ x in Ioi (0 : ℝ), F x) ≠ 0) :
    (∫ x, F x) = 2 * (∫ x in Ioi (0 : ℝ), F x) := by
  let a := (Ioi (0 : ℝ)).indicator F
  let b := (Ici (0 : ℝ)).indicator F
  have ha : (∫ x, a x) = ∫ x in Ioi (0 : ℝ), F x := by
    unfold a
    rw [integral_indicator measurableSet_Ioi]
  have hb : (∫ x, b x) = ∫ x in Ioi (0 : ℝ), F x := by
    unfold b
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hia : Integrable a :=
    Integrable.of_integral_ne_zero (ha.trans_ne hn)
  have hib : Integrable b :=
    Integrable.of_integral_ne_zero (hb.trans_ne hn)
  have hs (x : ℝ) : F x = a x + b (-x) := by
    unfold a b
    rcases le_or_gt x 0 with hx | hx
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx),
        indicator_of_mem (show -x ∈ Ici (0 : ℝ) from neg_nonneg.mpr hx),
        he, zero_add]
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
        indicator_of_notMem (show -x ∉ Ici (0 : ℝ) from
          not_le.mpr (neg_lt_zero.mpr hx)), add_zero]
  calc
    (∫ x, F x) = ∫ x, a x + b (-x) :=
      integral_congr_ae (Eventually.of_forall hs)
    _ = _ := by
      rw [integral_add hia hib.comp_neg, integral_neg_eq_self b, ha, hb, two_mul]

/-- The substitution `u = s²` reduces the absolute moments to the
Laplace integral for `u^((k-1)/2)`. -/
private theorem prj_half_moment (k : ℕ) :
    2 * (∫ s in Ioi (0 : ℝ), phi s * |s| ^ k) =
      Real.Gamma (((k : ℝ) + 1) / 2) * (2 : ℝ) ^ (((k : ℝ) + 1) / 2) /
        Real.sqrt (2 * Real.pi) := by
  let a : ℝ := ((k : ℝ) - 1) / 2
  have ha : -1 < a := by
    unfold a
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha' : 1 + a = ((k : ℝ) + 1) / 2 := by
    unfold a
    ring
  let g : ℝ → ℝ := fun u => Moving.kernel (1 / 2) u * u ^ a
  have hg : (∫ u in Ioi (0 : ℝ), g u) =
      Real.Gamma (((k : ℝ) + 1) / 2) * (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    calc
      _ = Real.Gamma (1 + a) / ((1 : ℝ) / 2) ^ (1 + a) :=
        (Moving.kernel_moment ha (by norm_num : (0 : ℝ) < 1 / 2)).2
      _ = _ := by
        rw [ha', one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]
  rw [← hg,
    ← integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2),
    ← integral_div, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  have hp : s * (s ^ (2 : ℝ)) ^ a = s ^ k := by
    calc
      _ = s ^ (1 : ℝ) * s ^ (2 * a) := by
        rw [Real.rpow_one, Real.rpow_mul hs.le]
      _ = _ := by
        rw [← Real.rpow_add hs,
          show 1 + 2 * a = (k : ℝ) by unfold a; ring,
          Real.rpow_natCast]
  have hk : Moving.kernel (1 / 2) (s ^ (2 : ℝ)) =
      Real.exp (-(s ^ 2) / 2) := by
    rw [Moving.kernel, Real.rpow_two]
    congr 1
    ring
  dsimp only [g, phi]
  rw [abs_of_pos hs, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, hk, ← hp]
  ring

private theorem prj_absolute_moment (k : ℕ) :
    (∫ s : ℝ, phi s * |s| ^ k) =
      Real.Gamma (((k : ℝ) + 1) / 2) * (2 : ℝ) ^ (((k : ℝ) + 1) / 2) /
        Real.sqrt (2 * Real.pi) := by
  have hp : 0 < 2 * (∫ s in Ioi (0 : ℝ), phi s * |s| ^ k) := by
    rw [prj_half_moment]
    exact div_pos
      (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity))
      (by positivity)
  have hn : (∫ s in Ioi (0 : ℝ), phi s * |s| ^ k) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hp
    exact lt_irrefl _ hp
  have he (s : ℝ) : phi (-s) * |-s| ^ k = phi s * |s| ^ k := by
    simp only [phi, abs_neg, show (-s) ^ 2 = s ^ 2 by ring]
  exact (prj_even_integral (fun s => phi s * |s| ^ k) he hn).trans
    (prj_half_moment k)

private theorem prj_phi_mass : (∫ s : ℝ, phi s) = 1 := by
  have h := prj_absolute_moment 0
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow] at h
  rw [h, div_eq_iff (by positivity), one_mul,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

private theorem prj_phi_integrable : Integrable phi :=
  Integrable.of_integral_ne_zero (prj_phi_mass.trans_ne one_ne_zero)

/-- The scalar first absolute moment used in the orientation argument. -/
theorem abs_first : (∫ s : ℝ, phi s * |s|) = 2 * phi 0 := by
  have h := prj_absolute_moment 1
  simp only [pow_one, Nat.cast_one,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    Real.Gamma_one, Real.rpow_one, one_mul] at h
  have h0 : phi 0 = 1 / Real.sqrt (2 * Real.pi) := by
    simp [phi]
  rw [h, h0]
  ring

theorem abs_first_integrable : Integrable (fun s : ℝ => phi s * |s|) :=
  Integrable.of_integral_ne_zero (abs_first.trans_ne (by unfold phi; positivity))

private theorem prj_phi_second : (∫ s : ℝ, phi s * s ^ 2) = 1 := by
  have h := prj_absolute_moment 2
  simp only [sq_abs, Nat.cast_ofNat] at h
  rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
    Real.Gamma_one_half_eq,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  rw [h, div_eq_iff (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### Product coordinates

The zero-dimensional normalization is the empty product of Lebesgue
measures. Including it makes the induction independent of a choice of
one-dimensional isometry.
-/

private theorem prj_zero_volume :
    volume (univ : Set (Euc 0)) = 1 := by
  have hm : MeasurePreserving
      (fun x : Fin 0 → ℝ => (WithLp.toLp 2 x : Euc 0)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 0)
  rw [← hm.map_eq, Measure.map_apply hm.measurable MeasurableSet.univ,
    Set.preimage_univ]
  change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))
    (univ : Set (Fin 0 → ℝ)) = 1
  have hb : (univ : Set (Fin 0 → ℝ)) =
      Set.pi univ (fun _ : Fin 0 => (univ : Set ℝ)) := by
    ext x
    simp [Set.mem_pi]
  rw [hb, Measure.pi_pi] <;> simp

private theorem prj_join_gaussian {m : ℕ} (s : ℝ) (z : Euc m) :
    G (ChordAverage.join (s,z)) = phi s * G z := by
  unfold G phi
  rw [ChordAverage.join_norm,
    show -(s ^ 2 + ‖z‖ ^ 2) / 2 = -(s ^ 2) / 2 + -(‖z‖ ^ 2) / 2 by ring,
    Real.exp_add, pow_succ (Real.sqrt (2 * Real.pi)) m,
    div_mul_div_comm, mul_comm (Real.sqrt (2 * Real.pi) ^ m)]

/-- Transfer both integrability and the integral through the coordinate
split. The factors can have either sign. -/
private theorem prj_separated {m : ℕ} {u : ℝ → ℝ} {v : Euc m → ℝ}
    (F : Euc (m+1) → ℝ) (hu : Integrable u) (hv : Integrable v)
    (h : ∀ s z, F (ChordAverage.join (s,z)) = u s * v z) :
    Integrable F ∧ (∫ x, F x) = (∫ s, u s) * (∫ z, v z) := by
  have hm : MeasurePreserving (ChordAverage.join (n := m))
      (volume.prod volume) volume := ChordAverage.join_preserving
  have hj : Integrable (fun p : ℝ × Euc m => F (ChordAverage.join p))
      (volume.prod volume) := by
    have he : (fun p : ℝ × Euc m => F (ChordAverage.join p)) =
        fun p => u p.1 * v p.2 := by
      funext p
      exact h p.1 p.2
    rw [he]
    exact hu.mul_prod hv
  refine ⟨(hm.integrable_comp_emb ChordAverage.join_embedding).mp hj, ?_⟩
  rw [← hm.integral_comp ChordAverage.join_embedding F, integral_prod _ hj]
  simp_rw [h, integral_const_mul, integral_mul_const]

private theorem prj_gaussian_mass (d : ℕ) :
    (∫ z : Euc d, G z) = 1 := by
  induction d with
  | zero =>
    have he : G (d := 0) = fun _ => (1 : ℝ) := by
      funext z
      have hz : z = 0 := by
        ext i
        exact Fin.elim0 i
      simp [hz, G]
    rw [he, integral_const, Measure.real, prj_zero_volume] <;> simp
  | succ m ih =>
    have hi : Integrable (G (d := m)) :=
      Integrable.of_integral_ne_zero (ih.trans_ne one_ne_zero)
    have h := prj_separated (m := m) (G (d := m+1))
      prj_phi_integrable hi (fun s z => prj_join_gaussian s z)
    exact h.2.trans (by rw [prj_phi_mass, ih, one_mul])

private theorem prj_gaussian_integrable (d : ℕ) :
    Integrable (G (d := d)) :=
  Integrable.of_integral_ne_zero ((prj_gaussian_mass d).trans_ne one_ne_zero)

/-! ### Orthogonal projection

Reflect the first coordinate vector onto the given unit normal. The
Euclidean norm and Lebesgue volume are invariant under this reflection.
-/

private theorem prj_marginal {d : ℕ} (hd : 2 ≤ d)
    (n : Euc d) (hn : ‖n‖ = 1) (f : ℝ → ℝ)
    (hf : Integrable (fun s => phi s * f s)) :
    Integrable (fun z => G z * f ⟪z,n⟫) ∧
    (∫ z, G z * f ⟪z,n⟫) = ∫ s, phi s * f s := by
  cases d with
  | zero => omega
  | succ m =>
    let e : Euc (m+1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    let R : Euc (m+1) ≃ₗᵢ[ℝ] Euc (m+1) :=
      (Submodule.span ℝ {e - n})ᗮ.reflection
    have hr : R e = n := Submodule.reflection_sub (he.trans hn.symm)
    have hG (z : Euc (m+1)) : G (R z) = G z := by
      simp only [G, R.norm_map]
    have hinner (s : ℝ) (z : Euc m) :
        ⟪R (ChordAverage.join (s,z)), n⟫ = s := by
      rw [← hr, R.inner_map_map]
      simp [e, EuclideanSpace.inner_single_right, ChordAverage.join_zero]
    let F : Euc (m+1) → ℝ := fun z => G z * f ⟪z,n⟫
    have hsplit (s : ℝ) (z : Euc m) :
        F (R (ChordAverage.join (s,z))) = (phi s * f s) * G z := by
      unfold F
      rw [hinner, hG, prj_join_gaussian]
      ring
    have hp := prj_separated (m := m) (fun z => F (R z)) hf
      (prj_gaussian_integrable m) hsplit
    change Integrable F ∧ (∫ z, F z) = ∫ s, phi s * f s
    refine ⟨(R.measurePreserving.integrable_comp_emb
      R.toHomeomorph.measurableEmbedding).mp hp.1, ?_⟩
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding F,
      hp.2, prj_gaussian_mass, mul_one]

/-- Sum the coordinate second moments to obtain the radial second
moment, including its absolute integrability. -/
private theorem prj_radial_second {d : ℕ} (hd : 2 ≤ d) :
    Integrable (fun z : Euc d => G z * ‖z‖ ^ 2) ∧
    (∫ z : Euc d, G z * ‖z‖ ^ 2) = (d : ℝ) := by
  have hi : Integrable (fun s : ℝ => phi s * s ^ 2) :=
    Integrable.of_integral_ne_zero (prj_phi_second.trans_ne one_ne_zero)
  let F (i : Fin d) (z : Euc d) := G z * (z i) ^ 2
  have hF (i : Fin d) :
      Integrable (F i) ∧ (∫ z, F i z) = 1 := by
    have h := prj_marginal hd (EuclideanSpace.single i 1)
      (by simp) (fun s => s ^ 2) hi
    have he (z : Euc d) :
        ⟪z, EuclideanSpace.single i (1 : ℝ)⟫ = z i := by
      simp [EuclideanSpace.inner_single_right]
    simp only [he, prj_phi_second] at h
    exact h
  have hfi (i : Fin d) (_hi : i ∈ (Finset.univ : Finset (Fin d))) :
      Integrable (F i) := (hF i).1
  have hsum (z : Euc d) : G z * ‖z‖ ^ 2 = ∑ i : Fin d, F i z := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [F, Real.norm_eq_abs, sq_abs]
  simp only [hsum]
  refine ⟨integrable_finsetSum _ hfi, ?_⟩
  rw [integral_finsetSum _ hfi]
  simp_rw [fun i => (hF i).2]
  simp

/-- The centered Gaussian identities used in the A2 profile argument.
The cancellation of the Laplacian is the difference of its radial
second moment and `d` times its mass. -/
theorem projections_proof {d : ℕ} (hd : 2 ≤ d) : Projections d := by
  have hg := prj_gaussian_integrable d
  have hs := prj_radial_second hd
  have hc := hg.const_mul (d : ℝ)
  have hl : lapG (d := d) =
      fun z => G z * ‖z‖ ^ 2 - (d : ℝ) * G z := by
    funext z
    unfold lapG
    ring
  refine ⟨hg, ?_, prj_gaussian_mass d, ?_, ?_⟩
  · rw [hl]
    exact hs.1.sub hc
  · rw [hl, integral_sub hs.1 hc, integral_const_mul, hs.2,
      prj_gaussian_mass, mul_one, sub_self]
  · intro n hn f _hf hi
    exact prj_marginal hd n hn f hi

end Profile
end Drum
end
