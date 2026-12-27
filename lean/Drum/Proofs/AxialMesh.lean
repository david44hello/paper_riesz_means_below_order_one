-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialContinuity
public import Drum.Proofs.AxialUniform

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

theorem mass_smul (v : Euc d → ℝ) (c : ℝ) : mass (c • v) = c^2 * mass v := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

theorem localQ_smul {u v : Euc d → ℝ} (hu : compactTest u) (hv : compactTest v)
    (h c : ℝ) : localQ h (c • u) (c • v) = c^2 * localQ h u v := by
  have hm : compactTest (mean u v) := (testFunctions _).smul_mem _ ((testFunctions _).add_mem hu hv)
  have he : mean (c • u) (c • v) = c • mean u v := by
    rw [mean,mean,← smul_add,smul_comm]
  rw [localQ,localQ,← smul_sub,he,mass_smul,mass_smul,energy_mul hm]
  ring

theorem ends {R : Direction d} {t : ℝ} {v : Euc d → ℝ} (ht : r ≤ |t|)
    (hs : tsupport v ⊆ Metric.ball 0 r) : slice R t v = 0 := by
  ext z
  exact (off_support (show coords R (t,z) ∉ tsupport v from
    fun hm => ht.not_gt (in_box R (hs hm)).1)).1

def gridQ (R : Direction d) (n : ℕ) (a h : ℝ) (v : Euc d → ℝ) :=
  ∑ i : Fin n, localQ h (slice R (tick a h i) v) (slice R (tick a h (i.val+1)) v)

theorem gridQ_smul (R : Direction d) (n : ℕ) (a h c : ℝ) {v : Euc d → ℝ}
    (hv : v ∈ testFunctions (Metric.ball 0 r)) :
    gridQ R n a h (c • v) = c^2 * gridQ R n a h v := by
  have hs (t) := compact_of_mem (slice_test R (compact_of_mem hv) hv.2.2 t)
  unfold gridQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,localQ_smul (hs _) (hs _)]

theorem gridQ_surface (R : Direction d) (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions (Metric.ball 0 r)) :
    gridQ R n a h v = ∑ i : Fin n, cellEval (fun _ : Unit => surface R r v) () a h i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hab : tick a h i < tick a h (i.val+1) := sub_pos.mp (by rw [tick_step];exact hh)
  have he := surface_eq R (compact_of_mem hv) hv.2.2 hab
  rw [tick_step] at he
  exact he.symm

theorem good_grid (R : Direction d) {V : TrialSpace d} (hdim : 0 < Module.finrank ℝ V)
    (hr : 0 < r) (hv : V ≤ testFunctions (Metric.ball 0 r)) (hs : Strict V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (h : ℝ), 0 < h ∧ h < δ ∧ tick (-r) h n = r ∧
      ∀ v : V, v ≠ 0 → gridQ R n (-r) h v < 0 := by
  let m := Module.finrank ℝ V
  have : NeZero m := ⟨hdim.ne'⟩
  have hfd := Module.finite_of_finrank_pos hdim
  let E : Euc m ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin
  let A := V.subtype.comp E.toLinearMap
  have ha : ∀ c, A c ∈ testFunctions (Metric.ball 0 r) := fun c => hv (E c).property
  let K := Metric.sphere (0 : Euc m) 1
  have hh (c) (hc : c ∈ K) : (∫ t in -r..r, surface R r (A c) t t) < 0 := by
    rw [diagonal R (compact_of_mem (ha c)) (ha c).2.2 hr]
    refine sub_neg.mpr (hs _ (E c).property ?_)
    have hn : c ≠ 0 := by
      intro he; simp [K,he] at hc
    exact fun hu => hn (E.injective ((Subtype.ext hu : E c = 0).trans (map_zero E).symm))
  obtain ⟨n,h,hp,hlt,hend,hneg⟩ := fine_mesh (isCompact_sphere _ _)
    (NormedSpace.sphere_nonempty.mpr zero_le_one : K.Nonempty)
    (show -r < r by linarith) (fun c => surface R r (A c)) (surf_cont R ha) hh hδ
  refine ⟨n,h,hp,hlt,hend,?_⟩
  intro v hv'
  obtain ⟨c,rfl⟩ := E.surjective v
  have hcn : c ≠ 0 := fun he => hv' (he ▸ map_zero E)
  have hc := norm_pos_iff.mpr hcn
  have hunit : ‖c‖⁻¹ • c ∈ K := by simp [K,Metric.mem_sphere,norm_smul,hcn]
  have hq : gridQ R n (-r) h (A (‖c‖⁻¹ • c)) < 0 := by
    rw [gridQ_surface R _ _ hp (ha _)]
    exact hneg _ hunit
  rw [map_smul,gridQ_smul R _ _ _ _ (ha _)] at hq
  exact neg_of_mul_neg_right hq (sq_nonneg _)

theorem mesh : MeshApproximation := by
  intro d hd R U ho hb V hdim hV hs
  obtain ⟨K,hK,hKU,hVK⟩ := compact_trials hV hdim
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open ho hKU
  obtain ⟨b,hb'⟩ := hb.subset_ball (0:Euc d)
  let r := max 1 b
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hball : V ≤ testFunctions (Metric.ball 0 r) :=
    fun u hu => ⟨(hV hu).1,(hV hu).2.1,
      (hV hu).2.2.trans (hb'.trans (Metric.ball_subset_ball (le_max_right _ _)))⟩
  obtain ⟨n,h,hpos,hsmall,hend,hq⟩ := good_grid R hdim hr hball hs hδ
  refine ⟨⟨n,-r,h,hpos,?_,?_,?_,hq⟩⟩
  · intro v
    exact ends (by simp [tick,abs_of_pos hr]) (hball v.property).2.2
  · intro v
    exact ends (by rw [hend]; exact le_abs_self _) (hball v.property).2.2
  · intro i t ht v
    have htest {b : ℝ} := slice_margin (U := U) (a := t) (b := b) R (compact_of_mem (hV v.property))
      (hball v.property).2.2 (hVK v.property).2.2 hsub
    have he := tick_step (-r) h i
    exact ⟨htest (by rw [abs_lt]; constructor <;> linarith [ht.1,ht.2]),
      htest (by rw [abs_lt]; constructor <;> linarith [ht.1,ht.2])⟩

end Axial
end Drum
end
