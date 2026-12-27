-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingSweep

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! Path measurability. A compact range meets a nonempty closed set exactly when
the infimum of the distances on a dense sample is zero. -/

def sampleIndex (k : Option ℕ) (j : ℕ) := match k with
  | none => j
  | some n => min j n

theorem sampled (p : Path d) (k : Option ℕ) :
    points p k = closure (Set.range (fun j => p (sampleIndex k j))) := by
  cases k with
  | none => rfl
  | some n =>
    have h : Set.range (fun j => p (sampleIndex (some n) j)) = points p (some n) := by
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨⟨min j n,by omega⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨j,by simp [sampleIndex,min_eq_left (Nat.le_of_lt_succ j.isLt)]⟩
    rw [h]
    exact (Set.Finite.isClosed (Set.finite_range _)).closure_eq.symm

theorem sample_mem (p : Path d) (k : Option ℕ) (j : ℕ) :
    p (sampleIndex k j) ∈ points p k := by
  rw [sampled]
  exact subset_closure ⟨j,rfl⟩

theorem sampled_compact {p : Path d} (h : FullRange (points p none)) (k : Option ℕ) :
    IsCompact (points p k) := by
  cases k with
  | none => exact h.1
  | some n => exact (Set.finite_range _).isCompact

theorem sample_subset (p : Path d) (k : Option ℕ) : points p k ⊆ points p none := by
  cases k with
  | none => exact Subset.refl _
  | some n => exact grid_subset _ _

theorem dist_criterion {p : Path d} (h : FullRange (points p none)) (k : Option ℕ)
    {A : Set (Euc d)} (ho : IsOpen A) (hn : Aᶜ.Nonempty) (x : Euc d) :
    x ∈ hits (points p k) Aᶜ ↔
    (⨅ j : ℕ, Metric.infDist (x + p (sampleIndex k j)) Aᶜ) = 0 := by
  let f (z : Euc d) := Metric.infDist (x+z) Aᶜ
  have hf : Continuous f := (Metric.continuous_infDist_pt _).comp (by fun_prop)
  obtain ⟨z,hz,hm⟩ := (sampled_compact h k).exists_isMinOn ⟨_,sample_mem p k 0⟩ hf.continuousOn
  have he : (⨅ j : ℕ, f (p (sampleIndex k j))) = f z := by
    refine le_antisymm ?_ (le_ciInf fun j => hm (sample_mem p k j))
    have hb : BddBelow (Set.range (fun j => f (p (sampleIndex k j)))) :=
      ⟨0,by rintro _ ⟨_,rfl⟩; exact Metric.infDist_nonneg⟩
    have H : points p k ⊆ {y | (⨅ j, f (p (sampleIndex k j))) ≤ f y} := by
      rw [sampled]
      refine closure_minimal ?_ (isClosed_le continuous_const hf)
      rintro _ ⟨i,rfl⟩
      exact ciInf_le hb i
    exact H hz
  change _ ↔ (⨅ j, f (p (sampleIndex k j))) = 0
  rw [he]
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact le_antisymm ((hm hy).trans_eq (Metric.infDist_zero_of_mem hxy)) Metric.infDist_nonneg
  · intro hy
    refine ⟨z,hz,?_⟩
    have hc : x+z ∈ closure Aᶜ := by
      by_contra hh
      exact (Metric.infDist_pos_iff_notMem_closure hn |>.mp hh).ne' hy
    rwa [ho.isClosed_compl.closure_eq] at hc

theorem swept_integrable {μ : Measure (Path d)} [IsProbabilityMeasure μ]
    (hc : ∀ᵐ p ∂μ, FullRange (points p none)) (k : Option ℕ) (A : Set (Euc d))
    (ho : IsOpen A) (hf : volume A < ⊤) : Integrable (fun p => swept A (points p k)) μ := by
  by_cases hn : Aᶜ.Nonempty
  · let f (j : ℕ) (w : Path d × Euc d) :=
      Metric.infDist (w.2 + w.1 (sampleIndex k j)) Aᶜ
    have hm (j : ℕ) : Measurable (f j) :=
      (Metric.continuous_infDist_pt _).measurable.comp
        (measurable_snd.add ((measurable_pi_apply _).comp measurable_fst))
    let B := {w : Path d × Euc d | w.2 ∈ A ∧ (⨅ j : ℕ, f j w) = 0}
    have hb : MeasurableSet B := (ho.measurableSet.preimage measurable_snd).inter
      (measurableSet_eq_fun (Measurable.iInf hm) measurable_const)
    have h : Measurable (fun p : Path d => vol (Prod.mk p ⁻¹' B)) :=
      (measurable_measure_prodMk_left (ν := volume) hb).ennreal_toReal
    refine (integrable_const (vol A)).mono' ?_ ?_
    · refine h.aestronglyMeasurable.congr ?_
      filter_upwards [hc] with p hp
      have he : Prod.mk p ⁻¹' B = exited A (points p k) := by
        ext x
        exact and_congr_right fun _ => (dist_criterion hp k ho hn x).symm
      rw [he]; rfl
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ swept _ _ from ENNReal.toReal_nonneg)]
      exact measureReal_mono inter_subset_left hf.ne
  · rw [Set.not_nonempty_iff_eq_empty] at hn
    simp [swept,exited,hits,hn,vol]

def sampleWidth (k : Option ℕ) (p : Path d) (n : Euc d) :=
  ⨆ j : ℕ, -⟪p (sampleIndex k j),n⟫

theorem width_as_sup {p : Path d} (h : FullRange (points p none)) (h0 : p 0 = 0)
    (k : Option ℕ) (n : Euc d) : sampleWidth k p n = width (points p k) n := by
  let f (z : Euc d) := -⟪z,n⟫
  have hf : Continuous f := by unfold f; fun_prop
  have hb := (((sampled_compact h k).image hf).insert 0).bddAbove
  have hle (j : ℕ) : f (p (sampleIndex k j)) ≤ width (points p k) n :=
    le_csSup hb (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (sample_mem p k j)))
  have hb' : BddAbove (Set.range (fun j => f (p (sampleIndex k j)))) := by
    refine ⟨width (points p k) n,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hle j
  have hs : points p k ⊆ {z | f z ≤ sampleWidth k p n} := by
    rw [sampled]
    refine closure_minimal ?_ (isClosed_le hf continuous_const)
    rintro _ ⟨j,rfl⟩
    exact le_ciSup hb' j
  refine le_antisymm (ciSup_le hle) (csSup_le (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl|⟨z,hz,rfl⟩)
  · have hi : f (p (sampleIndex k 0)) ≤ sampleWidth k p n := le_ciSup hb' 0
    rw [show sampleIndex k 0 = 0 by cases k <;> simp [sampleIndex],h0] at hi
    simpa [f] using hi
  · exact hs hz

theorem sample_width_meas (k : Option ℕ) :
    Measurable (fun w : Path d × Euc d => sampleWidth k w.1 w.2) := by
  apply Measurable.iSup
  intro j
  exact (show Continuous (fun w : Path d × Euc d => -⟪w.1 (sampleIndex k j),w.2⟫)
    by fun_prop).measurable

theorem grid_width_tends {p : Path d} (h : FullRange (points p none))
    (n : Euc d) (hn : ‖n‖ = 1) :
    Tendsto (fun i => sampleWidth (some i) p n) atTop (𝓝 (sampleWidth none p n)) := by
  have hb (k : Option ℕ) : BddAbove (Set.range (fun j => -⟪p (sampleIndex k j),n⟫)) := by
    refine ⟨radius (points p none),?_⟩
    rintro _ ⟨j,rfl⟩
    have hh := (neg_le_abs _).trans (abs_real_inner_le_norm (p (sampleIndex k j)) n)
    rw [hn,mul_one] at hh
    exact hh.trans ((radius_bound h.1).2 _ (sample_subset p k (sample_mem p k j)))
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨j,hj⟩ : ∃ j, a < -⟪p j,n⟫ := by
      by_contra! H
      exact ha.not_ge (ciSup_le H)
    filter_upwards [eventually_ge_atTop j] with i hi
    have h1 : -⟪p (sampleIndex (some i) j),n⟫ ≤ sampleWidth (some i) p n :=
      le_ciSup (hb _) j
    rw [show sampleIndex (some i) j = j by exact min_eq_left hi] at h1
    exact hj.trans_le h1
  · intro b hb'
    refine Eventually.of_forall fun i => lt_of_le_of_lt (ciSup_le fun j => ?_) hb'
    exact le_ciSup (hb none) (sampleIndex (some i) j)

/-- Fixed-domain Brownian inputs. The scalar projection means on finite
grids are independent of direction. Only the full-range mean is specified. -/
structure BrownianData (d : ℕ) (q : Heat) (t : ℝ) where
  μ : Measure (Path d)
  prob : IsProbabilityMeasure μ
  paths : ∀ᵐ p ∂μ, FullRange (points p none) ∧ p 0 = 0
  moments : Integrable (fun p => (1 + radius (points p none))^d + radius (points p none)) μ
  isotropic : ∀ i : ℕ, ∀ n m : Euc d, ‖n‖ = 1 → ‖m‖ = 1 →
    (∫ p, width (points p (some i)) n ∂μ) = ∫ p, width (points p (some i)) m ∂μ
  reflection : ∀ n : Euc d, ‖n‖ = 1 →
    (∫ p, width (points p none) n ∂μ) = q.coeff t
  killing : ∀ A : Set (Euc d), IsFiniteVolOpen A →
    (∫ p, swept A (points p none) ∂μ) = q.value A t

def Brownian (d : ℕ) : Prop :=
  ∀ q : Heat, q ≠ .resolvent → ∀ t : ℝ, 0 < t → Nonempty (BrownianData d q t)

variable {q : Heat} {t : ℝ}

theorem mixed_width (P : BrownianData d q t) (k : Option ℕ)
    {ν : Measure (Euc d)} (hν : NormalLaw ν) {a : ℝ}
    (he : ∀ n : Euc d, ‖n‖ = 1 → (∫ p, width (points p k) n ∂P.μ) = a) :
    Integrable (fun p => meanWidth ν (points p k)) P.μ ∧
      (∫ p, meanWidth ν (points p k) ∂P.μ) = a := by
  let := P.prob
  let := hν.1
  have hi : Integrable (Function.uncurry (fun p n => width (points p k) n)) (P.μ.prod ν) := by
    refine (P.moments.comp_fst ν).mono' ?_ ?_
    · refine (sample_width_meas k).aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.paths] with w hw
      exact width_as_sup hw.1 hw.2 _ _
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.paths,
        Measure.quasiMeasurePreserving_snd.ae hν.2] with w hw hn
      obtain ⟨h0,h1⟩ := width_bound hw.1.1 (sample_subset _ k) hn
      simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg h0]
      have := (radius_bound hw.1.1).1
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  refine ⟨hi.integral_prod_left,?_⟩
  unfold meanWidth
  rw [integral_integral_swap hi]
  calc
    _ = ∫ _ : Euc d, a ∂ν := integral_congr_ae (hν.2.mono he)
    _ = _ := by simp

theorem pathData_of_projection (hd : 1 ≤ d) (P : BrownianData d q t) :
    Nonempty (PathData d q t) := by
  let := P.prob
  let n : Euc d := EuclideanSpace.single ⟨0,hd⟩ 1
  have hn : ‖n‖ = 1 := by simp [n]
  let means (k : Option ℕ) := ∫ p, width (points p k) n ∂P.μ
  refine ⟨⟨P.μ,P.prob,P.paths,P.moments,means,P.reflection n hn,?_,?_,
    swept_integrable (P.paths.mono fun _ hp => hp.1),P.killing⟩⟩
  · have H (k : Option ℕ) : means k = ∫ p, sampleWidth k p n ∂P.μ := by
      refine integral_congr_ae ?_
      filter_upwards [P.paths] with p hp using (width_as_sup hp.1 hp.2 k n).symm
    rw [← P.reflection n hn]
    change Tendsto (fun i => means (some i)) atTop (𝓝 (means none))
    simp_rw [H]
    refine tendsto_integral_of_dominated_convergence _ ?_ P.moments ?_ ?_
    · intro i
      exact ((sample_width_meas (some i)).comp
        (measurable_id.prodMk (measurable_const (a := n)))).aestronglyMeasurable
    · intro i
      filter_upwards [P.paths] with p hp
      obtain ⟨h0,h1⟩ := width_bound hp.1.1 (grid_subset p i) hn
      rw [width_as_sup hp.1 hp.2,Real.norm_eq_abs,abs_of_nonneg h0]
      have := (radius_bound hp.1.1).1
      exact h1.trans (le_add_of_nonneg_left (by positivity))
    · filter_upwards [P.paths] with p hp using grid_width_tends hp.1 n hn
  · intro k ν hν
    apply mixed_width P k hν
    intro m hm
    cases k with
    | none => exact (P.reflection m hm).trans (P.reflection n hn).symm
    | some i => exact P.isotropic i m n hm hn

theorem brownian_laws (hd : 1 ≤ d) (hw : Brownian d) : PathLaws d := by
  intro q hq t ht
  obtain ⟨P⟩ := hw q hq t ht
  exact pathData_of_projection hd P

end Moving
end Drum
end
