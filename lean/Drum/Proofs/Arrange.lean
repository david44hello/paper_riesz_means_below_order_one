-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.RearrangeDefs
public import Drum.Proofs.Variational

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Rearrange
variable {d : ℕ}

/-! ## Rearrangement into the equal-volume ball

For the volume bound in the discrete comparison, we use the kernel formulation of
symmetrization. The only rearrangement input is the strict moment
improvement in `Polarization`. All compactness and support arguments
below take place on the zero-extended functions.
-/

private theorem far_point [Nontrivial (Euc d)] (R : ℝ) : ∃ z : Euc d, R ≤ ‖z‖ := by
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty.mpr (le_max_right R 0) :
    (Metric.sphere (0 : Euc d) (max R 0)).Nonempty)
  rw [Metric.mem_sphere, dist_zero_right] at hz
  exact ⟨z, hz.symm ▸ le_max_left _ _⟩

private theorem ball_vol [Nontrivial (Euc d)] (r : ℝ) (hr : 0 ≤ r) :
    vol (Metric.ball (0 : Euc d) r) = r ^ d * unitBallVol d := by
  unfold vol unitBallVol
  rw [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

private theorem compact_vol_lt [Nontrivial (Euc d)] {U K : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hK : IsCompact K) (hKU : K ⊆ U) : vol K < vol U := by
  have hne : (U \ K).Nonempty := by
    by_contra h
    have heq : U = K := Subset.antisymm (fun x hx => by
      by_contra hx'
      exact h ⟨x, hx, hx'⟩) hKU
    rcases isClopen_iff.mp (show IsClopen U from ⟨heq.symm ▸ hK.isClosed, hU.1⟩) with h0|h1
    · simpa [h0] using hU.2.2
    · obtain ⟨r, hr⟩ := hU.2.1.subset_ball (0 : Euc d)
      obtain ⟨z, hz⟩ := far_point (d := d) r
      exact hz.not_gt (by simpa [Metric.mem_ball] using hr (show z ∈ U by rw [h1]; trivial))
  have hp : 0 < volume (U \ K) := (hU.1.sdiff hK.isClosed).measure_pos volume hne
  have hsum := measure_sdiff_add_inter (μ := volume) U hK.measurableSet
  rw [inter_eq_self_of_subset_right hKU] at hsum
  have hfin := hU.2.1.measure_lt_top (μ := volume)
  have hfin' := (measure_mono (μ := volume) (sdiff_subset (s := U) (t := K))).trans_lt hfin
  have hsum' := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin'.ne hK.measure_lt_top.ne] at hsum'
  exact (lt_add_of_pos_left _ (ENNReal.toReal_pos hp.ne' hfin'.ne)).trans_eq hsum'

/-- The common Lipschitz and support bounds give a compact family in the
compact-open topology, hence uniform convergence on the whole common support. -/
private def family (d : ℕ) (L : ℝ≥0) (R : ℝ) : Set C(Euc d, ℝ) :=
  {g | LipschitzWith L g ∧ ∀ x, R ≤ ‖x‖ → g x = 0}

private theorem compact_family [Nontrivial (Euc d)] (L : ℝ≥0) (R : ℝ) :
    IsCompact (family d L R) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have heq : ContinuousMap.toFun '' family d L R =
        {g : Euc d → ℝ | LipschitzWith L g} ∩ {g | ∀ x, R ≤ ‖x‖ → g x = 0} := by
      ext g
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hg
        exact ⟨⟨g, hg.1.continuous⟩, hg, rfl⟩
    rw [heq]
    obtain ⟨z, hz⟩ := far_point (d := d) R
    refine (isCompact_univ_pi (fun x : Euc d =>
      isCompact_closedBall (0 : ℝ) (L * dist x z))).of_isClosed_subset
        ((isClosed_setOfPred_lipschitzWith L).inter ?_) ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply x) continuous_const
    · intro g hg x _
      rw [Metric.mem_closedBall, ← hg.2 z hz]
      exact hg.1.dist_le_mul x z
  · exact (LipschitzWith.uniformEquicontinuous _ L fun g => g.property.1).equicontinuous

variable {L : ℝ≥0} {R M : ℝ}

private theorem support_sub {g : Euc d → ℝ} (hoff : ∀ x, R ≤ ‖x‖ → g x = 0) :
    Function.support g ⊆ Metric.ball (0 : Euc d) R := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_not_ge (fun h => hx (hoff x h))

private theorem bounded_support {g : Euc d → ℝ} (hoff : ∀ x, R ≤ ‖x‖ → g x = 0) :
    HasCompactSupport g :=
  (isCompact_closedBall (0 : Euc d) R).of_isClosed_subset (isClosed_tsupport g)
    (closure_minimal ((support_sub hoff).trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall)

private theorem support_finite {g : Euc d → ℝ} (hoff : ∀ x, R ≤ ‖x‖ → g x = 0) :
    volume (Function.support g) ≠ ⊤ :=
  ((measure_mono (support_sub hoff)).trans_lt Metric.isBounded_ball.measure_lt_top).ne

/-- Fatou for the support indicators. Every nonzero value of the limit
belongs to all sufficiently late supports. -/
private theorem closed_support (hM : 0 ≤ M) :
    IsClosed {g : family d L R | vol (Function.support g.val) ≤ M} := by
  apply IsSeqClosed.isClosed
  intro u g hu hlim
  let A (n : ℕ) := ⋂ m ≥ n, Function.support (u m).val
  have hmono : Monotone A := by
    intro n m hnm x hx
    exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (hnm.trans hk)
  have hs : Function.support g.val ⊆ ⋃ n, A n := by
    intro x hx
    have ht : Tendsto (fun n => (u n).val x) atTop (𝓝 (g.val x)) :=
      (((continuous_eval_const x).comp continuous_subtypeVal).tendsto g).comp hlim
    obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually_ne hx)
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr hn⟩
  have hb : volume (Function.support g.val) ≤ ENNReal.ofReal M := by
    refine (measure_mono hs).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun n => (measure_mono
      (show A n ⊆ Function.support (u n).val from fun _ h => mem_iInter₂.mp h n le_rfl)).trans ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (support_finite (u n).property.2) hM).2 (hu n)
  exact (ENNReal.le_ofReal_iff_toReal_le (support_finite g.property.2) hM).1 hb

/-- For a continuous family with a common compact support bound, the
full-space integral is a continuous function of the parameters. -/
private theorem continuous_int {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → Euc d → ℝ}
    (hc : Continuous (Function.uncurry F))
    (hoff : ∀ b x, R ≤ ‖x‖ → F b x = 0) :
    Continuous (fun b => ∫ x, F b x) := by
  refine (continuous_parametric_integral_of_continuous (μ := volume) hc
    (isCompact_closedBall (0 : Euc d) R)).congr ?_
  intro b
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hoff b x (le_of_not_ge hx)

private theorem family_eval :
    Continuous (fun p : family d L R × Euc d => p.1.val p.2) :=
  continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

private theorem continuous_mass [CompactSpace (family d L R)] :
    Continuous (fun g : family d L R => mass g.val) := by
  unfold mass
  apply continuous_int (R := R)
  · exact family_eval.pow 2
  · intro g x hx
    simp [g.property.2 x hx]

private theorem continuous_moment [CompactSpace (family d L R)] :
    Continuous (fun g : family d L R => moment g.val) := by
  unfold moment
  apply continuous_int (R := R)
  · exact continuous_snd.norm.mul family_eval
  · intro g x hx
    simp [g.property.2 x hx]

private theorem continuous_pair [CompactSpace (family d L R)] {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (fun g : family d L R => integralPair g.val w) := by
  have hk : Continuous (fun p : family d L R × Euc d =>
      ∫ y, p.1.val y * w (dist p.2 y)) := by
    apply continuous_int (R := R)
    · exact (family_eval.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hw.comp (continuous_fst.snd.dist continuous_snd))
    · intro p y hy
      simp [p.1.property.2 y hy]
  unfold integralPair
  apply continuous_int (R := R)
  · exact family_eval.mul hk
  · intro g x hx
    simp [g.property.2 x hx]

private theorem compact_candidates [CompactSpace (family d L R)]
    (f : Euc d → ℝ) (hM : 0 ≤ M) :
    IsCompact {g : family d L R | Candidate f L R M g.val} := by
  have hn : IsClosed {g : family d L R | ∀ x, 0 ≤ g.val x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const
      ((continuous_eval_const x).comp continuous_subtypeVal)
  have he : IsClosed {g : family d L R | mass g.val = mass f} :=
    isClosed_eq continuous_mass continuous_const
  have hp : IsClosed {g : family d L R | ∀ w : ℝ → ℝ, Continuous w → AntitoneOn w (Ici 0) →
      integralPair f w ≤ integralPair g.val w} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun hw => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_pair hw)
  have eq : {g : family d L R | Candidate f L R M g.val} =
      {g : family d L R | ∀ x, 0 ≤ g.val x} ∩ {g | vol (Function.support g.val) ≤ M} ∩
      {g | mass g.val = mass f} ∩ {g | ∀ w : ℝ → ℝ, Continuous w → AntitoneOn w (Ici 0) →
        integralPair f w ≤ integralPair g.val w} := by
    ext g
    constructor
    · intro h
      exact ⟨⟨⟨h.nonneg, h.support⟩, h.equal⟩, h.major⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, g.property.1, g.property.2, h2, h3, h4⟩
  rw [eq]
  exact (((hn.inter (closed_support hM)).inter he).inter hp).isCompact

/-- Existence of a least-moment candidate. -/
private theorem minimize [Nontrivial (Euc d)] {f : Euc d → ℝ}
    (hf : Candidate f L R M f) :
    ∃ g, Candidate f L R M g ∧ ∀ h, Candidate f L R M h → moment g ≤ moment h := by
  let : CompactSpace (family d L R) := isCompact_iff_compactSpace.mp (compact_family L R)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hf.support
  let f' : family d L R := ⟨⟨f, hf.lip.continuous⟩, hf.lip, hf.off⟩
  obtain ⟨g, hg, hmin⟩ := (compact_candidates (L := L) (R := R) f hM).exists_isMinOn
    ⟨f', hf⟩ continuous_moment.continuousOn
  refine ⟨g.val, hg, fun h hh => ?_⟩
  let h' : family d L R := ⟨⟨h, hh.lip.continuous⟩, hh.lip, hh.off⟩
  exact hmin (show h' ∈ {a : family d L R | Candidate f L R M a.val} from hh)

/-- At a minimizer, a positive value forces the entire strictly smaller
ball into the support. The resulting volume bound is closed in the point,
so it also holds on the topological support. -/
private theorem support_in_ball [Nontrivial (Euc d)] (hd : 2 ≤ d)
    {U : Set (Euc d)} (hU : IsBoundedPosOpen U) (hlt : M < vol U)
    {f g : Euc d → ℝ} (hg : Candidate f L R M g)
    (hrad : ∀ x y, ‖x‖ < ‖y‖ → g y ≤ g x) :
    tsupport g ⊆ equalVolBall U := by
  have hs : tsupport g ⊆ {x : Euc d | ‖x‖ ^ d * unitBallVol d ≤ M} := by
    refine closure_minimal ?_ (isClosed_le
      ((continuous_norm.pow d).mul continuous_const) continuous_const)
    intro x hx
    have hb : Metric.ball (0 : Euc d) ‖x‖ ⊆ Function.support g := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact (lt_of_lt_of_le (lt_of_le_of_ne (hg.nonneg x) (Ne.symm hx)) (hrad y x hy)).ne'
    change ‖x‖ ^ d * unitBallVol d ≤ M
    rw [← ball_vol _ (norm_nonneg x)]
    exact (ENNReal.toReal_mono (support_finite hg.off) (measure_mono hb)).trans hg.support
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hq : 0 < vol U / unitBallVol d := div_pos hU.isFiniteVolOpen.vol_pos hω
  have hr : 0 < volRadius U := Real.rpow_pos_of_pos hq _
  have heq : volRadius U ^ d = vol U / unitBallVol d := by
    rw [volRadius, one_div, Real.rpow_inv_natCast_pow hq.le (by omega : d ≠ 0)]
  intro x hx
  rw [equalVolBall, Metric.mem_ball, dist_zero_right]
  by_contra! h
  have hp := pow_le_pow_left₀ hr.le h d
  rw [heq] at hp
  exact ((div_le_iff₀ hω).mp hp).not_gt ((hs hx).trans_lt hlt)

/-- Passing from a signed initial function to its absolute value can only
increase a pair integral with a nonnegative kernel. -/
private theorem pair_le_abs {f : Euc d → ℝ} (hf : Continuous f)
    (hoff : ∀ x, R ≤ ‖x‖ → f x = 0) {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ r, 0 ≤ r → 0 ≤ w r) :
    integralPair f w ≤ integralPair (fun x => |f x|) w := by
  have hc : Continuous (fun x : Euc d => ∫ y, |f y| * w (dist x y)) := by
    apply continuous_int (R := R)
    · exact (hf.abs.comp continuous_snd).mul (hw.comp (continuous_fst.dist continuous_snd))
    · intro x y hy
      simp [hoff y hy]
  have hi : Integrable (fun x => |f x| * ∫ y, |f y| * w (dist x y)) := by
    refine (hf.abs.mul hc).integrable_of_hasCompactSupport (bounded_support (R := R) ?_)
    intro x hx
    simp [hoff x hx]
  unfold integralPair
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
  apply le_of_eq
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [abs_mul, abs_of_nonneg (hn (dist x y) dist_nonneg)])

/-- A compactly supported smooth function has globally bounded derivative. -/
private theorem lip_abs {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x => |f x|) := by
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  let L : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0)⟩
  have hl : LipschitzWith L f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by simp)) (fun x => hC x)
  refine ⟨L, ?_⟩
  simpa only [one_mul, Function.comp_def, Real.norm_eq_abs] using
    (lipschitzWith_one_norm : LipschitzWith 1 (fun t : ℝ => ‖t‖)).comp hl

/-- Compact symmetrization by moment minimization. The strict volume gap
between the test support and the open domain places the entire topological
support of the minimizer inside the open equal-volume ball. -/
theorem ball_comparison (hd : 2 ≤ d) (hp : Polarization d) : BallComparison d := by
  let : NeZero d := ⟨by omega⟩
  intro U hU f hf
  obtain ⟨hs, hc, hsub⟩ := hf
  obtain ⟨L, hL⟩ := lip_abs hs hc
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport f) from hc).isBounded.subset_ball (0 : Euc d)
  have hoff : ∀ x, R ≤ ‖x‖ → f x = 0 := by
    intro x hx
    by_contra h
    have hb := hR (subset_tsupport f (Function.mem_support.mpr h))
    rw [Metric.mem_ball, dist_zero_right] at hb
    exact hx.not_gt hb
  let a : Euc d → ℝ := fun x => |f x|
  let M := vol (tsupport f)
  have hlt : M < vol U := compact_vol_lt hU hc hsub
  have ha : Candidate a L R M a := by
    refine ⟨fun x => abs_nonneg _, hL, fun x hx => by simp [a, hoff x hx], ?_, rfl,
      fun _ _ _ => le_rfl⟩
    refine ENNReal.toReal_mono (show IsCompact (tsupport f) from hc).measure_lt_top.ne
      (measure_mono ?_)
    intro x hx
    exact subset_tsupport f (Function.mem_support.mpr fun h => hx (by simp [a, h]))
  obtain ⟨g, hg, hmin⟩ := minimize ha
  have hrad : ∀ x y, ‖x‖ < ‖y‖ → g y ≤ g x := by
    intro x y hxy
    by_contra! h
    obtain ⟨k, hk, hlt'⟩ := hp a L R M g hg x y hxy h
    exact hlt'.not_ge (hmin k hk)
  refine ⟨g, hg.lip.continuous, bounded_support hg.off, support_in_ball hd hU hlt hg hrad,
    hg.equal.trans ?_, fun w hw hw' hn => ?_⟩
  · simp [a, mass, sq_abs]
  · exact (pair_le_abs hs.continuous hoff hw hn).trans (hg.major w hw hw')

end Rearrange
end Drum
end
