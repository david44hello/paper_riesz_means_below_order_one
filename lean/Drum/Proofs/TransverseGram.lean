-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.FreeEnds
public import Drum.Proofs.Sign
public import Drum.Proofs.TransverseFields

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Real Classical

namespace Transverse

variable {d m : ℕ} {U : Set (Euc d)} {v : Euc d → ℝ}

variable {n : ℕ} {P : Window n} {v w : Euc (n+1) → ℝ} {U : Set (Euc (n+1))}
    {F : Frame n m}

theorem Window.eq_one (h : P.Covers v) (t : ℝ) (y : Euc n)
    (hy : P.point t y ∈ tsupport v) : P.χ y = 1 := by
  simpa [Window.point, plane] using (h _ hy).2

theorem gram_W_le (hc : P.Covers v) (hv : v ∈ testFunctions U)
    (h : Modes F) (hf : Contract F P.χ) (t : ℝ) (x : Vec m) :
    form (gram P F (W v) t) x ≤ len2 x := by
  have hw := W_local hv
  have hs := (h.synth_smooth x).continuous
  have hi : Integrable (fun y => (P.χ y * synth F x y) ^ 2) := by
    simp_rw [mul_pow]
    exact compact_mul (u := fun y => P.χ y ^ 2)
      (P.compact.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num))
      (P.smooth.continuous.pow 2) (hs.pow 2)
  rw [gram_form P h (hw.compact hv.2.1) hw.cont]
  refine le_trans (integral_mono
    (slice_integrable P t (hw.compact hv.2.1) hw.cont (hs.pow 2)) hi ?_) (hf x)
  intro y
  by_cases hy : P.point t y ∈ tsupport v
  · have ht : W v (P.point t y) ≤ 1 := by
      unfold W; nlinarith [Real.sin_sq_add_cos_sq (c * v (P.point t y)), sq_nonneg (cos (c * v (P.point t y)))]
    simp only [Window.eq_one hc t y hy, one_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) ht
  · simp only [hw.zero _ hy, zero_mul]
    exact sq_nonneg _

theorem gram_Q_nonneg (hv : v ∈ testFunctions U) (h : Modes F) (t : ℝ) (x : Vec m) :
    0 ≤ form (gram P F (kinetic v) t) x := by
  have hk := kinetic_local hv
  rw [gram_form P h (hk.compact hv.2.1) hk.cont]
  exact integral_nonneg fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (grad_nonneg v _)) (sq_nonneg _)

theorem gram_cont (P : Window n) (h : Modes F)
    (hw : HasCompactSupport w) (hc : Continuous w) : Continuous (gram P F w) := by
  apply continuous_matrix
  intro j k
  let g := fun y => F.row y j * F.row y k
  let K := drop P.i '' tsupport w
  have hK : IsCompact K := (show IsCompact (tsupport w) from hw).image (drop_smooth (k := 1) P.i).continuous
  have hg : Continuous g := (h.smooth j).continuous.mul (h.smooth k).continuous
  obtain ⟨M,hM⟩ := hw.exists_bound_of_continuous hc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable (K.indicator (fun _ => M * B)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  change Continuous (fun t => ∫ y, w (P.point t y) * g y)
  apply continuous_of_dominated (fun t => (slice_integrable P t hw hc hg).aestronglyMeasurable)
    _ hi
  · filter_upwards with y
    exact (hc.comp ((charts P.i P.a).continuous.comp
      (continuous_id.prodMk (continuous_const (y := y))))).mul continuous_const
  · intro t
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, norm_mul]
      exact mul_le_mul (hM _) (hB _ hy) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
    · have he : w (P.point t y) = 0 := by
        by_contra hh
        exact hy ⟨_, subset_tsupport w hh, drop_insert _ _ _⟩
      rw [indicator_of_notMem hy, he, zero_mul, norm_zero]

def waveSum (P : Window n) (F : Frame n m) (u : ℝ → Euc m) (x : Euc (n+1)) :=
  synth F (u (x P.i - P.a)) (drop P.i x)

def trialMap (P : Window n) (F : Frame n m) :
    (ℝ → Euc m) →ₗ[ℝ] (Euc (n+1) → ℝ) where
  toFun u x := P.χ (drop P.i x) * waveSum P F u x
  map_add' u z := by ext; simp [waveSum, synth, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' r u := by
    ext
    simp [waveSum, synth, mul_assoc, Finset.mul_sum, smul_eq_mul, mul_left_comm]

def slice (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ) : CountSlice (n+1) m where
  axis := P.i
  a := P.a
  b := P.b
  R := Matrix.diagonal (fun j => √(F.f j))
  T := gram P F (W v)
  Q := gram P F (kinetic v)
  E := fun _ => 0
  K := fun t => Matrix.of fun j k => (F.f j - F.f k) ^ 2 * gram P F (W v) t j k / 2
  J := trialMap P F

theorem raw_smooth (P : Window n) (h : Modes F) {u : ℝ → Euc m} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (waveSum P F u) := by
  have ht := hu.comp ((EuclideanSpace.proj (𝕜 := ℝ) P.i).contDiff.sub (contDiff_const (c := P.a)))
  unfold waveSum synth
  apply ContDiff.sum
  intro j _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ht).mul
    (((h.smooth j).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : WithTop ℕ∞))).comp (drop_smooth _))

theorem trialMap_smooth (P : Window n) (h : Modes F) {u : ℝ → Euc m} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (trialMap P F u) :=
  ((P.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : WithTop ℕ∞))).comp (drop_smooth _)).mul
    (raw_smooth P h hu)

theorem L_entry (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ)
    (t : ℝ) (j k : Fin m) :
    (slice P F v).L t j k = (F.f j ^ 2 + F.f k ^ 2) / 2 * gram P F (W v) t j k -
      gram P F (kinetic v) t j k := by
  have he : (slice P F v).R * (slice P F v).R = Matrix.diagonal F.f := by
    simp only [slice, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (F.pos i).le
  rw [CountSlice.L, he, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [slice, add_zero, Matrix.of_apply]
  ring

theorem L_symm (P : Window n) (F : Frame n m) (v : Euc (n+1) → ℝ) (t : ℝ) :
    ((slice P F v).L t).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro j k
  rw [L_entry, L_entry, star_trivial, gram_symm _ _ _ _ k j, gram_symm _ _ (kinetic v) _ k j]
  ring

theorem K_cont (P : Window n) (h : Modes F) (hv : v ∈ testFunctions U) :
    Continuous (slice P F v).K := by
  have ht := gram_cont P h (W_test hv).2.1 (W_test hv).1.continuous
  apply continuous_matrix
  intro j k
  change Continuous (fun t => (F.f j - F.f k) ^ 2 * gram P F (W v) t j k / 2)
  fun_prop

end Transverse
end Drum
end
