-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialClip

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Fourier realization uses only the ordinary symbols and the product
formula for multiplication by an indicator. No trace bounds are fields. -/
structure SpectrumData (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  W : Multipliers d H
  hat : H →ₗ[ℝ] CSpace (d-1)
  inner_eq : ∀ u v, inner ℂ (hat u) (hat v) = (⟪u,v⟫:ℂ)
  mul_S : ∀ u, ∀ᵐ p ∂volume, hat (W.L.S u) p = (low p:ℂ)*hat u p
  mul_F : ∀ u, ∀ᵐ p ∂volume, hat (W.L.F u) p = (hemi p:ℂ)*hat u p
  mul_M : ∀ u, ∀ᵐ p ∂volume, hat (W.L.P.M u) p = (exterior (d-1)).indicator (hat u) p
  mul_N : ∀ u, compactTest u → ∀ᵐ p ∂volume,
    hat (W.N (W.lift u)) p = (high p:ℂ)*hat (W.lift u) p
  section_proj : ∀ S : Set (Plane d), IsOpen S → Bornology.IsBounded S →
    ∃ χ : Exterior H,
      (∀ u ∈ testFunctions S, χ.M (W.lift u) = W.lift u) ∧
      (∀ u (q : Plane d), Integrable (fun p => ceP S (q-p)*hat u p)) ∧
      (∀ u, ∀ᵐ q ∂volume, hat (χ.M u) q = ∫ p, ceP S (q-p)*hat u p)

def SpectralRepresentation : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      Nonempty (SpectrumData d H)

namespace SpectrumData

variable (P : SpectrumData d H) {S : Set (Plane d)} (χ : Exterior H)
  (hI : ∀ u (q : Plane d), Integrable (fun p => ceP S (q-p)*P.hat u p))
  (hχ : ∀ u, ∀ᵐ q ∂volume, P.hat (χ.M u) q = ∫ p, ceP S (q-p)*P.hat u p)

theorem hat_norm (u : H) : ‖P.hat u‖^2 = ‖u‖^2 := by
  have h := P.inner_eq u u
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]; exact h

theorem eval_frame {A : Fin m → H} (hA : Short A) {k : Plane d → Plane d → ℂ}
    (hk : squareK k) (B : Fin m → H)
    (he : ∀ i, ∀ᵐ q ∂volume, P.hat (B i) q = ∫ p, k q p * P.hat (A i) p) :
    ∑ i, ‖B i‖^2 ≤ massK k := by
  simp_rw [← P.hat_norm]
  exact kernel_bound P.hat P.inner_eq hA hk (fun i => P.hat (B i)) he

include hχ in
theorem plane_kernel (u : H) :
    ∀ᵐ q ∂volume, P.hat (χ.M (P.W.L.S u)) q = ∫ p, planeK S q p * P.hat u p := by
  filter_upwards [hχ (P.W.L.S u)] with q hq
  rw [hq]
  refine integral_congr_ae ?_
  filter_upwards [P.mul_S u] with p hp
  rw [hp,planeK]; ring

def leftPart (L : Free H) := (comm L χ).comp (LinearMap.id - L.P.M)
def coarse (L : Free H) := L.P.M.comp (comm L χ)
def fine (L : Free H) := leftPart χ L - coarse χ L

theorem outer_eq (u : H) :
    coarse χ P.W.L u = P.W.L.P.M (leftPart χ P.W.L u) := by
  let L := P.W.L
  have hz : L.P.M (comm L χ (L.P.M u)) = 0 := by
    simp [comm,L.kill,L.kill']
  change L.P.M (comm L χ u) = L.P.M (comm L χ (u - L.P.M u))
  rw [map_sub,map_sub,hz,sub_zero]

include hχ hI in
theorem comm_kernel (u : H) :
    ∀ᵐ q ∂volume, P.hat (comm P.W.L χ u) q =
      ∫ p, (((hemi q:ℂ) - (hemi p:ℂ)) * ceP S (q-p)) * P.hat u p := by
  let L := P.W.L
  have he : P.hat (comm L χ u) = P.hat (L.F (χ.M u)) - P.hat (χ.M (L.F u)) :=
    map_sub _ _ _
  rw [he]
  filter_upwards [Lp.coeFn_sub (P.hat (L.F (χ.M u))) (P.hat (χ.M (L.F u))),
    P.mul_F (χ.M u),hχ u,hχ (L.F u)] with q hq hf hc hc'
  rw [hq, Pi.sub_apply,hf,hc,hc', ← integral_const_mul,
    ← integral_sub ((hI u q).const_mul _) (hI (L.F u) q)]
  refine integral_congr_ae ?_
  filter_upwards [P.mul_F u] with p hp
  rw [hp]; ring

include hχ hI in
theorem low_kernel (u : H) :
    ∀ᵐ q ∂volume, P.hat (leftPart χ P.W.L u) q =
      ∫ p, inK S q p * P.hat (P.W.L.S u) p := by
  change ∀ᵐ q ∂volume, P.hat (comm P.W.L χ (u-P.W.L.P.M u)) q = _
  filter_upwards [P.comm_kernel χ hI hχ (u-P.W.L.P.M u)] with q hq
  rw [hq,map_sub]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (P.hat u) (P.hat (P.W.L.P.M u)),P.mul_M u,P.mul_S u] with p hp hm hs
  rw [hp, Pi.sub_apply,hm,hs,inK]
  by_cases h : p ∈ exterior (d-1)
  · have h' : 1 ≤ ‖rad p‖ := h
    have hl : low p = 0 := by
      rw [low,hemi,Real.sqrt_eq_zero_of_nonpos (by nlinarith : 1-‖rad p‖^2 ≤ 0)]
      simp
    simp [h,hl]
  · have h' : ‖rad p‖ < 1 := not_le.mp h
    have hl : 0 < low p := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
      (by nlinarith [norm_nonneg (rad p)]))
    rw [indicator_of_notMem h,sub_zero,Complex.ofReal_div,Complex.ofReal_sub]
    have hl' : (low p:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp

theorem ae_off (hm : 1 ≤ m) : ∀ᵐ p : Euc m ∂volume, ‖rad p‖ ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_sphere volume (0:Euc m) (1/(2*π)))
  intro p hp
  have h : ‖rad p‖ = 1 := not_not.mp hp
  rw [rad,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π)] at h
  rw [Metric.mem_sphere,dist_zero_right,eq_div_iff (by positivity)]
  linarith

include hχ hI in
theorem high_kernel (hd : 2 ≤ d) {v : Plane d → ℝ} (hv : compactTest v) :
    ∀ᵐ q ∂volume, P.hat (comm P.W.L χ (P.W.L.P.M (P.W.lift v))) q =
      ∫ p, outK S q p * P.hat (P.W.N (P.W.lift v)) p := by
  filter_upwards [P.comm_kernel χ hI hχ (P.W.L.P.M (P.W.lift v))] with q hq
  rw [hq]
  refine integral_congr_ae ?_
  filter_upwards [P.mul_M (P.W.lift v),P.mul_N v hv,ae_off (by omega : 1 ≤ d-1)] with p hm hn he
  rw [hm,hn,outK]
  rcases lt_or_gt_of_ne he with h|h
  · have hl : high p = 0 := by
      rw [high,excess,Real.sqrt_eq_zero_of_nonpos (by nlinarith [norm_nonneg (rad p)] :
        ‖rad p‖^2-1 ≤ 0)]
      simp
    have hp : p ∉ exterior (d-1) := not_le.mpr h
    simp [hp,hl]
  · have ht : 0 < high p := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
    have hm : hemi p = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
    have hp : p ∈ exterior (d-1) := h.le
    have ht' : (high p:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [indicator_of_mem hp,hm,Complex.ofReal_zero,sub_zero,Complex.ofReal_div]
    field_simp

theorem outer_kernel {u v : H} {k : Plane d → Plane d → ℂ}
    (he : ∀ᵐ q ∂volume, P.hat v q = ∫ p, k q p * P.hat u p) :
    ∀ᵐ q ∂volume, P.hat (P.W.L.P.M v) q =
      ∫ p, clipK (exterior (d-1)) k q p * P.hat u p := by
  filter_upwards [P.mul_M v,he] with q hq hr
  rw [hq]
  by_cases h : q ∈ exterior (d-1) <;> simp [clipK,h,hr]

theorem inner_kernel {u v : H} {k : Plane d → Plane d → ℂ}
    (he : ∀ᵐ q ∂volume, P.hat v q = ∫ p, k q p * P.hat u p) :
    ∀ᵐ q ∂volume, P.hat (v-P.W.L.P.M v) q =
      ∫ p, clipK (exterior (d-1))ᶜ k q p * P.hat u p := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (P.hat v) (P.hat (P.W.L.P.M v)),P.mul_M v,he] with q he' hq hr
  rw [he',Pi.sub_apply,hq]
  by_cases h : q ∈ exterior (d-1) <;> simp [clipK,h,hr]

theorem short_of_orth {f : Fin m → H} (hf : Orthonormal ℝ f) : Short f :=
  fun c => (orth_sum hf c).le

theorem realize (P : SpectrumData d H) (hd : 2 ≤ d)
    (ho : IsOpen S) (hb : Bornology.IsBounded S) : Nonempty (Realizes P.W S) := by
  obtain ⟨χ,hs,hI,hχ⟩ := P.section_proj S ho hb
  obtain ⟨hplane,hpt⟩ := plane_cost ho hb
  obtain ⟨hin,ht⟩ := in_cost (by omega : 1 ≤ d-1) ho hb
  obtain ⟨hout,hout'⟩ := out_cost (by omega : 1 ≤ d-1) ho hb
  have he := exterior_meas (d-1)
  let J : Slab P.W.L := {
    χ := χ
    inside := fine χ P.W.L
    outside := coarse χ P.W.L
    column := fun u => sub_add_cancel _ _
    outer := fun _ => rfl
    tr := massK (planeK S)
    cross := massK (clipK (exterior (d-1)) (inK S))
    minus := massK (inK S)
    plus := massK (outK S)
    traceHS := fun m f hf =>
      P.eval_frame (short_of_orth hf) hplane _ (fun i => P.plane_kernel χ hχ (f i))
    crossHS := fun m f hf => by
      rw [cross_cost]
      exact P.eval_frame (short_of_orth hf) (clip_cost he hplane) _
        (fun i => P.outer_kernel (P.plane_kernel χ hχ (f i)))
    outsideHS := fun m f hf => by
      refine P.eval_frame hf (clip_cost he hin) _ fun i => ?_
      rw [P.outer_eq]
      exact P.outer_kernel (P.low_kernel χ hI hχ (f i))
    insideHS := fun m f hf => by
      rw [← split_cost he hin, add_sub_cancel_right]
      refine P.eval_frame hf (clip_cost he.compl hin) _ fun i => ?_
      rw [fine,LinearMap.sub_apply,P.outer_eq]
      exact P.inner_kernel (P.low_kernel χ hI hχ (f i))
  }
  refine ⟨⟨J,?_,fun u hu => J.mem.mpr (hs u hu),?_,ht,hout'⟩⟩
  · intro k f hm hf
    exact P.eval_frame hf hout _ (fun i => P.high_kernel χ hI hχ hd (hm i))
  · let e : Euc d := EuclideanSpace.single ⟨0,by omega⟩ 1
    obtain ⟨R,_⟩ := direction hd (show ‖e‖ = 1 by simp [e])
    change massK (planeK S) = _
    rw [hpt,norm_constant hd R,mul_div_cancel_right₀ _ (by positivity)]

end SpectrumData

theorem fourier_sections (h : SpectralRepresentation) : FourierSections := by
  intro d hd
  obtain ⟨H,hH,hH',⟨P⟩⟩ := h hd
  exact ⟨H,hH,hH',P.W,fun _ ho hb => P.realize hd ho hb⟩

end Axial
end Drum
end
