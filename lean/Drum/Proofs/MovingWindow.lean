-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingApprox

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A4 uniformity. Weighted L¹ continuity of the beta tests follows by
integrating their minimum with the limiting test. This handles a moving
singularity even for orders below one. -/

variable {s e : ℕ → ℝ} {σ E : ℝ}

theorem gamma_at {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma (fun n => by
    have hn : 0 ≤ (n:ℝ) := by positivity
    linarith)).continuousAt

theorem moment_continuous {a : ℝ} (ha : -1 < a)
    (hs : Tendsto s atTop (𝓝 σ)) (he : Tendsto e atTop (𝓝 E))
    (hσ : 0 < σ) (hE : 0 < E) (hsi : ∀ i, 0 < s i) (hei : ∀ i, 0 < e i) :
    Tendsto (fun i => ∫ x in Ioi 0, cutoff (s i) (e i) x * x^a) atTop
      (𝓝 (∫ x in Ioi 0, cutoff σ E x * x^a)) := by
  simp_rw [fun i => (cutoff_moment ha (hsi i) (hei i)).2, (cutoff_moment ha hσ hE).2]
  have ha' : 0 < 1+a := by linarith
  exact (he.rpow (hs.const_add _) (Or.inl hE.ne')).mul
    ((((gamma_at hσ).tendsto.comp hs).const_mul _).div
      ((gamma_at (add_pos ha' hσ)).tendsto.comp (hs.const_add _)) (by positivity))

theorem weight_test (hd : 1 ≤ d) (hσ : 0 < σ) (hE : 0 < E) :
    IntegrableOn (fun x => cutoff σ E x * weight d x) (Ioi 0) :=
  weighted_integrable hd _ (fun _ ha => (cutoff_moment ha hσ hE).1)

theorem weight_decompose (hd : 1 ≤ d) (hσ : 0 < σ) (hE : 0 < E) :
    (∫ x in Ioi 0, cutoff σ E x * weight d x) =
      (∫ x in Ioi 0, cutoff σ E x * x^((d:ℝ)/2)) +
      (∫ x in Ioi 0, cutoff σ E x * x^((d:ℝ)/2-1)) +
      (∫ x in Ioi 0, cutoff σ E x * x^(((d-1:ℕ):ℝ)/2)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have h (a : ℝ) (ha : -1 < a) := (cutoff_moment ha hσ hE).1
  simp only [weight, mul_add]
  rw [integral_add (f := fun x => cutoff σ E x * x^((d:ℝ)/2) +
    cutoff σ E x * x^((d:ℝ)/2-1)) ((h _ (by linarith)).add (h _ (by linarith)))
    (h _ (by linarith [Nat.cast_nonneg (α := ℝ) (d-1)])),
    integral_add (h _ (by linarith)) (h _ (by linarith))]

theorem cutoff_nonneg (σ E x : ℝ) : 0 ≤ cutoff σ E x := by
  unfold cutoff
  split
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

theorem scheffe {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ i, Integrable (f i) μ) (hj : Integrable g μ)
    (hp : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x) (hq : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (ht : Tendsto (fun i => ∫ x, f i x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i => ∫ x, |f i x - g x| ∂μ) atTop (𝓝 0) := by
  let M (i : ℕ) (x : ℝ) := min (f i x) (g x)
  have hM (i : ℕ) : Integrable (M i) μ := by
    refine hj.mono' ((hi i).aestronglyMeasurable.inf hj.aestronglyMeasurable) ?_
    filter_upwards [hp i,hq] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hd : Tendsto (fun i => ∫ x, M i x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun i => (hM i).aestronglyMeasurable) hj ?_ ?_
    · intro i
      filter_upwards [hp i,hq] with x hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
      exact min_le_right _ _
    · filter_upwards [hl] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  have he (i : ℕ) : (∫ x, |f i x - g x| ∂μ) =
      (∫ x, f i x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, M i x ∂μ) := by
    have H (x : ℝ) : |f i x - g x| = f i x + g x - 2 * M i x := by unfold M; grind
    simp_rw [H]
    rw [integral_sub (f := fun x => f i x + g x) ((hi i).add hj) ((hM i).const_mul 2),
      integral_add (hi i) hj, integral_const_mul]
  simp_rw [he]
  have h := (ht.add_const (∫ x, g x ∂μ)).sub (hd.const_mul 2)
  rwa [show (∫ x, g x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, g x ∂μ) = 0 by ring] at h

theorem cutoff_continuous (hd : 1 ≤ d)
    (hs : Tendsto s atTop (𝓝 σ)) (he : Tendsto e atTop (𝓝 E))
    (hσ : 0 < σ) (hE : 0 < E) (hsi : ∀ i, 0 < s i) (hei : ∀ i, 0 < e i) :
    Tendsto (fun i => ∫ x in Ioi 0, |cutoff (s i) (e i) x * weight d x -
      cutoff σ E x * weight d x|) atTop (𝓝 0) := by
  refine scheffe (fun i => weight_test hd (hsi i) (hei i)) (weight_test hd hσ hE) ?_ ?_ ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (cutoff_nonneg _ _ _) (weight_nonneg _ (show 0 < x from hx).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (cutoff_nonneg _ _ _) (weight_nonneg _ (show 0 < x from hx).le)
  · have h0 : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), x ≠ E := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp
    filter_upwards [h0] with x hx
    refine Tendsto.mul_const _ ?_
    rcases lt_or_gt_of_ne hx with h | h
    · rw [cutoff, ite_eq_left h]
      refine (((he.sub_const x).rpow (hs.sub_const 1) (Or.inl (sub_pos.mpr h).ne'))).congr' ?_
      filter_upwards [he.eventually (lt_mem_nhds h)] with i hi
      rw [cutoff, ite_eq_left (show x < e i from hi)]
    · rw [cutoff, ite_eq_right h.not_gt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he.eventually (gt_mem_nhds h)] with i hi
      rw [cutoff, ite_eq_right (show e i < x from hi).not_gt]
  · simp_rw [fun i => weight_decompose hd (hsi i) (hei i), weight_decompose hd hσ hE]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
    have h (a : ℝ) (ha : -1 < a) := moment_continuous ha hs he hσ hE hsi hei
    exact ((h _ (by linarith)).add (h _ (by linarith))).add
      (h _ (by linarith [Nat.cast_nonneg (α := ℝ) (d-1)]))

variable {m : ℕ → ℝ} {Y : ℕ → Set (Euc d)}

theorem window_residual (hb : SignedBound) (hj : HeatTraceComparison) (hd : 1 ≤ d)
    (hY : ∀ i, IsFiniteVolOpen (Y i)) (hm : ∀ᶠ i in atTop, 0 < m i)
    (h : ∀ t : ℝ, 0 < t → Limit m (fun i => traceLoss (Y i) t) (Heat.trace.coeff t))
    (hs : Tendsto s atTop (𝓝 σ)) (he : Tendsto e atTop (𝓝 E))
    (hσ : 0 < σ) (hE : 0 < E) (hsi : ∀ i, 0 < s i) (hei : ∀ i, 0 < e i) :
    Tendsto (fun i => rieszNorm d (s i) (e i) / s i *
      (deficit (Y i) (s i) (e i) / m i - surfaceCoeff d (s i) / Real.sqrt (e i)))
      atTop (𝓝 0) := by
  let r := residual m Y
  have H (i : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
    residual_pair (m := m) (Y := Y) (i := i) ((betaTests hd a b ha hb).2 _ (hY i))
      (betaTests hd a b ha hb).1
  have hb' := residual_bound hb hj hd hY hm (h 6 (by norm_num))
  have H0 := (vanishes_of_approx (approximation hd) hσ hE
    (residual_laplace (laplaceTests hb hd) hY h) (fun i => (H i _ _ hσ hE).1) hb').2
  obtain ⟨C,hC,hb'⟩ := hb'
  have hc := (cutoff_continuous hd hs he hσ hE hsi hei).const_mul C
  rw [mul_zero] at hc
  let F (i : ℕ) (x : ℝ) := cutoff (s i) (e i) x * r i x
  let G (i : ℕ) (x : ℝ) := cutoff σ E x * r i x
  have hh : Tendsto (fun i => (∫ x in Ioi 0, F i x) - ∫ x in Ioi 0, G i x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hc
    filter_upwards [hb'] with i hi
    have hi' := (weight_test hd (hsi i) (hei i)).sub (weight_test hd hσ hE)
    rw [← integral_sub (H i _ _ (hsi i) (hei i)).1 (H i _ _ hσ hE).1,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi'.abs.const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    simp only [← sub_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (weight_nonneg _ hx'.le)]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hi _ hx') (abs_nonneg _)
  have hh' := hh.add H0
  rw [zero_add] at hh'
  refine hh'.congr (fun i => ?_)
  change ((∫ x in Ioi 0, F i x) - ∫ x in Ioi 0, G i x) + (∫ x in Ioi 0, G i x) = _
  rw [sub_add_cancel]
  unfold F r
  rw [(H i _ _ (hsi i) (hei i)).2]
  ring

def prediction (U : Set (Euc d)) (σ E : ℝ) :=
  surfaceCoeff d σ * sizeAtOne U * E ^ (-(1 : ℝ)/2)

def relative (U S : Set (Euc d)) (η σ E : ℝ) :=
  (1 - η) * prediction U σ E ≤ deficit S σ E - (vol S - vol U) ∧
    deficit S σ E ≤ (1 + η) * prediction U σ E

theorem weyl_tends (d : ℕ) (hs : Tendsto s atTop (𝓝 σ)) (hσ : 0 < σ) :
    Tendsto (fun i => weylConst (s i) d) atTop (𝓝 (weylConst σ d)) := by
  have h1 := (gamma_at (show 0 < 1+σ by positivity)).tendsto.comp (hs.const_add 1)
  have h2 := (gamma_at (show 0 < 1+σ+(d:ℝ)/2 by positivity)).tendsto.comp
    ((hs.const_add 1).add_const ((d:ℝ)/2))
  exact h1.div (h2.const_mul _) (by positivity)

theorem relative_of_close {U S : Set (Euc d)} {η : ℝ} (hE : 0 < E) (hm : 0 < sizeAtOne U)
    (h : |deficit S σ E / sizeAtOne U - surfaceCoeff d σ / Real.sqrt E| <
      η/2 * (surfaceCoeff d σ / Real.sqrt E))
    (hv : (vol S - vol U) / sizeAtOne U < η/2 * (surfaceCoeff d σ / Real.sqrt E)) :
    relative U S η σ E := by
  have he : prediction U σ E = surfaceCoeff d σ / Real.sqrt E * sizeAtOne U := by
    unfold prediction
    rw [neg_div, Real.rpow_neg hE.le, ← Real.sqrt_eq_rpow]
    ring
  unfold relative
  rw [he]
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  constructor
  · rw [← mul_assoc, ← le_div_iff₀ hm, sub_div]
    linarith
  · rw [← mul_assoc, ← div_le_iff₀ hm]
    linarith

variable {U S : ℕ → Set (Euc d)} {η : ℝ}

theorem relative_eventually (hb : SignedBound) (hj : HeatTraceComparison) (hd : 1 ≤ d)
    (hS : ∀ i, IsFiniteVolOpen (S i)) (hm : ∀ᶠ i in atTop, 0 < scale U i)
    (hv : Limit (scale U) (fun i => vol (S i) - vol (U i)) 0)
    (h : ∀ t : ℝ, 0 < t → Limit (scale U) (fun i => traceLoss (S i) t) (Heat.trace.coeff t))
    (hs : Tendsto s atTop (𝓝 σ)) (he : Tendsto e atTop (𝓝 E))
    (hσ : 0 < σ) (hE : 0 < E) (hsi : ∀ i, 0 < s i) (hei : ∀ i, 0 < e i) (hη : 0 < η) :
    ∀ᶠ i in atTop, relative (U i) (S i) η (s i) (e i) := by
  have ht := window_residual hb hj hd hS hm h hs he hσ hE hsi hei
  have hw := weylConst_pos hσ.le d
  have hw' := weylConst_pos hσ.le (d-1)
  have hc : Tendsto (fun i => surfaceCoeff d (s i) / Real.sqrt (e i)) atTop
      (𝓝 (surfaceCoeff d σ / Real.sqrt E)) :=
    ((weyl_tends (d-1) hs hσ).div ((weyl_tends d hs hσ).const_mul 4) (by positivity)).div
      he.sqrt (by positivity)
  have hk : Tendsto (fun i => rieszNorm d (s i) (e i) / s i) atTop (𝓝 (rieszNorm d σ E / σ)) :=
    ((weyl_tends d hs hσ).mul (he.rpow (hs.const_add _) (Or.inl hE.ne'))).div hs hσ.ne'
  have hr := ht.div hk (div_pos (rieszNorm_pos _ hσ hE) hσ).ne'
  rw [zero_div] at hr
  have hit := hr.abs
  rw [abs_zero] at hit
  have ht' := hc.const_mul (η/2)
  have hp : 0 < η/2 * (surfaceCoeff d σ / Real.sqrt E) := by unfold surfaceCoeff; positivity
  filter_upwards [hm, hit.eventually (gt_mem_nhds (half_pos hp)),
    hv.eventually (gt_mem_nhds (half_pos hp)),
    ht'.eventually (lt_mem_nhds (half_lt_self hp))] with i hi hi' hv' hi''
  have he' := lt_trans hi' hi''
  simp only [Pi.div_apply] at he'
  rw [mul_div_cancel_left₀ _ (div_pos (rieszNorm_pos d (hsi i) (hei i)) (hsi i)).ne'] at he'
  exact relative_of_close (hei i) hi he' (lt_trans hv' hi'')

theorem compact_windows (hb : SignedBound) (hj : HeatTraceComparison) (hd : 1 ≤ d)
    (hS : ∀ i, IsFiniteVolOpen (S i)) (hm : ∀ᶠ i in atTop, 0 < scale U i)
    (hv : Limit (scale U) (fun i => vol (S i) - vol (U i)) 0)
    (h : ∀ t : ℝ, 0 < t → Limit (scale U) (fun i => traceLoss (S i) t) (Heat.trace.coeff t))
    {a B δ b : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ E ∈ Set.Icc a B, ∀ σ ∈ Set.Icc δ b, relative (U i) (S i) η σ E := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose j hj' e he s hs hbad using hn
  obtain ⟨⟨E,σ⟩,⟨hE,hσ⟩,φ,hφ,hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun n => (e n,s n)) (fun n => ⟨he n,hs n⟩)
  let k := j ∘ φ
  have hk : Tendsto k atTop atTop := (tendsto_atTop_mono hj' tendsto_id).comp hφ.tendsto_atTop
  have H := relative_eventually (U := U ∘ k) (S := S ∘ k) (s := s ∘ φ) (e := e ∘ φ)
    hb hj hd (fun i => hS _) (hk.eventually hm) (hv.comp hk)
    (fun t ht => (h t ht).comp hk) ((continuous_snd.tendsto _).comp hlim)
    ((continuous_fst.tendsto _).comp hlim)
    (hδ.trans_le hσ.1) (ha.trans_le hE.1)
    (fun i => hδ.trans_le (hs _).1) (fun i => ha.trans_le (he _).1) hη
  obtain ⟨i,hi⟩ := H.exists
  exact hbad (φ i) hi

end Moving
end Drum
end
