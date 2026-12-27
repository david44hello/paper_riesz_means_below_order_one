-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.MovingTrace

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

/-! A4. Weak transfer on (0,∞). Use the count gap before division by the
Weyl density. This moves all powers of x into the weight. -/

def profile (d : ℕ) (x : ℝ) : ℝ := weylConst 0 (d-1) / 4 * x ^ (((d-1:ℕ):ℝ)/2)
def weight (d : ℕ) (x : ℝ) : ℝ :=
  x ^ ((d:ℝ)/2) + x ^ ((d:ℝ)/2-1) + x ^ (((d-1:ℕ):ℝ)/2)

def kernel (t x : ℝ) := Real.exp (-t*x)
def cutoff (σ E x : ℝ) := if x < E then (E - x) ^ (σ-1) else 0

def Paired (p f : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn (fun x => p x * f x) (Ioi 0) ∧ (∫ x in Ioi 0, p x * f x) = a

def heatNorm (d : ℕ) (t : ℝ) := t * (4 * Real.pi * t)^((d:ℝ)/2)
def rieszNorm (d : ℕ) (σ E : ℝ) := weylConst σ d * E ^ ((d:ℝ)/2 + σ)

theorem rieszNorm_pos (d : ℕ) {σ E : ℝ} (hσ : 0 < σ) (hE : 0 < E) :
    0 < rieszNorm d σ E := mul_pos (weylConst_pos hσ.le _) (by positivity)

/-- The two explicit test evaluations, for the counting function and the model. -/
def LaplaceTests (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t →
    Paired (kernel t) (profile d) (Heat.trace.coeff t / heatNorm d t) ∧
    ∀ Y : Set (Euc d), IsFiniteVolOpen Y →
      Paired (kernel t) (countGap Y) (traceLoss Y t / heatNorm d t)

def BetaTests (d : ℕ) : Prop :=
  ∀ σ E : ℝ, 0 < σ → 0 < E →
    Paired (cutoff σ E) (profile d) (rieszNorm d σ E / σ * (surfaceCoeff d σ / Real.sqrt E)) ∧
    ∀ Y : Set (Euc d), IsFiniteVolOpen Y →
      Paired (cutoff σ E) (countGap Y) (rieszNorm d σ E / σ * deficit Y σ E)

inductive LaplaceSpan : (ℝ → ℝ) → Prop
  | test (t : ℝ) (ht : 0 < t) : LaplaceSpan (kernel t)
  | add {p q : ℝ → ℝ} (hp : LaplaceSpan p) (hq : LaplaceSpan q) :
      LaplaceSpan (fun x => p x + q x)
  | smul (b : ℝ) {p : ℝ → ℝ} (hp : LaplaceSpan p) : LaplaceSpan (fun x => b * p x)

def Approximation (d : ℕ) : Prop :=
  ∀ σ E : ℝ, 0 < σ → 0 < E → ∀ ε : ℝ, 0 < ε → ∃ p : ℝ → ℝ, LaplaceSpan p ∧
    IntegrableOn (fun x => |cutoff σ E x - p x| * weight d x) (Ioi 0) ∧
    (∫ x in Ioi 0, |cutoff σ E x - p x| * weight d x) < ε

def residual (m : ℕ → ℝ) (Y : ℕ → Set (Euc d)) (i : ℕ) (x : ℝ) :=
  countGap (Y i) x / m i - profile d x

def Vanishes (r : ℕ → ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ i, IntegrableOn (fun x => p x * r i x) (Ioi 0)) ∧
  Tendsto (fun i => ∫ x in Ioi 0, p x * r i x) atTop (𝓝 0)

variable {Y : ℕ → Set (Euc d)} {m : ℕ → ℝ} {r : ℕ → ℝ → ℝ} {σ E : ℝ}

theorem laplaceSpan_vanishes (h : ∀ t, 0 < t → Vanishes r (kernel t))
    {p : ℝ → ℝ} (hp : LaplaceSpan p) : Vanishes r p := by
  induction hp with
  | test t ht => exact h t ht
  | @add p q _ _ ih jh =>
    simp only [Vanishes, add_mul]
    refine ⟨fun i => (ih.1 i).add (jh.1 i), ?_⟩
    simp_rw [fun i => integral_add (ih.1 i) (jh.1 i)]
    simpa using ih.2.add jh.2
  | smul b _ ih =>
    simp only [Vanishes, mul_assoc, integral_const_mul]
    exact ⟨fun i => (ih.1 i).const_mul _, by simpa using ih.2.const_mul b⟩

theorem vanishes_of_approx (ha : Approximation d) (hσ : 0 < σ) (hE : 0 < E)
    (h : ∀ t, 0 < t → Vanishes r (kernel t))
    (hi : ∀ i, IntegrableOn (fun x => cutoff σ E x * r i x) (Ioi 0))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x : ℝ, 0 < x → |r i x| ≤ C * weight d x) :
    Vanishes r (cutoff σ E) := by
  obtain ⟨C, hc, hC⟩ := hb
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨p, hp, hi', he⟩ := ha σ E hσ hE (ε / 2 / C) (by positivity)
  obtain ⟨hp1, hp2⟩ := laplaceSpan_vanishes h hp
  filter_upwards [hC, Metric.tendsto_nhds.mp hp2 (ε/2) (by positivity)] with i hbi hpi
  refine lt_of_le_of_lt (dist_triangle _ (∫ x in Ioi 0, p x * r i x) _) ?_
  refine lt_of_lt_of_eq (add_lt_add ?_ hpi) (add_halves ε)
  rw [dist_eq_norm, ← integral_sub (hi i) (hp1 i)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi'.const_mul C) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hbi x hx) (abs_nonneg _)
  · rw [integral_const_mul, mul_comm]
    exact (lt_div_iff₀ hc).mp he

theorem residual_pair {p : ℝ → ℝ} {a b : ℝ} {i : ℕ}
    (h : Paired p (countGap (Y i)) a) (h' : Paired p (profile d) b) :
    Paired p (residual m Y i) (a / m i - b) := by
  simp only [Paired, residual, mul_sub, ← mul_div_assoc]
  refine ⟨(h.1.div_const _).sub h'.1, ?_⟩
  rw [integral_sub (h.1.div_const _) h'.1, integral_div, h.2, h'.2]

theorem residual_laplace (htest : LaplaceTests d) (hY : ∀ i, IsFiniteVolOpen (Y i))
    (h : ∀ t : ℝ, 0 < t → Limit m (fun i => traceLoss (Y i) t) (Heat.trace.coeff t)) :
    ∀ t : ℝ, 0 < t → Vanishes (residual m Y) (kernel t) := by
  intro t ht
  obtain ⟨hp, hq⟩ := htest t ht
  have H (i : ℕ) := residual_pair (m := m) (Y := Y) (i := i) (hq _ (hY i)) hp
  refine ⟨fun i => (H i).1, ?_⟩
  simp_rw [fun i => (H i).2, div_right_comm _ (heatNorm d t) (m _)]
  simpa using (((h t ht).div_const (heatNorm d t)).sub_const (Heat.trace.coeff t / heatNorm d t))

theorem count_bound (hb : SignedBound) (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (hE : 0 < E) :
    |countGap U E| ≤ 616 * loss U 1 * weylConst 0 d *
      (E ^ ((d:ℝ)/2) + (d:ℝ) / 12 * E ^ ((d:ℝ)/2 - 1)) := by
  let s := timeScale d 0 (Real.sqrt E)
  have hs : 0 < s := timeScale_pos hd le_rfl (Real.sqrt_pos.mpr hE)
  have hw := weylConst_pos (le_refl 0) d
  obtain ⟨h1,h2⟩ := hb hd hU (Real.sqrt_pos.mpr hE) (le_refl 0)
  have h3 : |deficit U 0 E| ≤ 616 * loss U s := by
    rw [← freq_energy U _ hE]
    exact abs_le.mpr ⟨by change -616 * loss U s ≤ _ at h1; linarith,
      by change _ ≤ 32 * loss U s at h2; linarith [loss_nonneg U hs.le]⟩
  have h4 : loss U s ≤ (1 + s) * loss U 1 := by
    rcases le_total s 1 with h | h
    · exact (loss_mono U hs.le h).trans (by nlinarith [loss_nonneg U zero_le_one])
    · exact (loss_ratio U zero_lt_one h).trans (by linarith [loss_nonneg U zero_le_one])
  have hgap : countGap U E = deficit U 0 E * (weylConst 0 d * E^((d:ℝ)/2)) := by
    simp only [countGap, deficit, riesz, ite_true, add_zero]
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  rw [hgap, abs_mul, abs_of_pos (by positivity : 0 < weylConst 0 d * E^((d:ℝ)/2))]
  refine (mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num)))
    (by positivity : 0 ≤ weylConst 0 d * E^((d:ℝ)/2))).trans_eq ?_
  unfold s timeScale
  rw [Real.sq_sqrt hE.le, Real.rpow_sub_one hE.ne']
  ring


theorem residual_bound (hb : SignedBound) (hj : HeatTraceComparison) (hd : 1 ≤ d)
    (hY : ∀ i, IsFiniteVolOpen (Y i)) (hm : ∀ᶠ i in atTop, 0 < m i)
    (h : Limit m (fun i => traceLoss (Y i) 6) (Heat.trace.coeff 6)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x, 0 < x → |residual m Y i x| ≤ C * weight d x := by
  let K := 616 * (Heat.trace.coeff 6 + 1) * weylConst 0 d
  let B := weylConst 0 (d-1) / 4
  have hw := weylConst_pos (le_refl 0) d
  have hK : 0 < K := by
    have := coeff_pos Heat.trace (show (0:ℝ) < 6 by norm_num)
    unfold K; positivity
  have hB : 0 < B := div_pos (weylConst_pos le_rfl _) (by norm_num)
  refine ⟨K + K * (d:ℝ) / 12 + B, by positivity, ?_⟩
  filter_upwards [hm, h.eventually (gt_mem_nhds (lt_add_one (Heat.trace.coeff 6)))] with i hi he
  intro x hx
  have hJ := (hj hd (hY i) (show 0 < (6:ℝ) by norm_num)).1
  norm_num only [div_self (by norm_num : (6:ℝ) ≠ 0)] at hJ
  have hD : loss (Y i) 1 / m i ≤ Heat.trace.coeff 6 + 1 :=
    (div_le_div_of_nonneg_right hJ hi.le).trans (le_of_lt he)
  let a := x ^ ((d:ℝ)/2)
  let b := x ^ ((d:ℝ)/2 - 1)
  let c := x ^ (((d-1:ℕ):ℝ)/2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hbb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have h0 : |countGap (Y i) x / m i| ≤ K * (a + (d:ℝ)/12 * b) := by
    rw [abs_div, abs_of_pos hi]
    refine (div_le_div_of_nonneg_right (count_bound hb hd (hY i) hx) hi.le).trans ?_
    calc
      _ = 616 * (loss (Y i) 1 / m i) * weylConst 0 d * (a + (d:ℝ)/12 * b) := by
        unfold a b; ring
      _ ≤ _ := by unfold K; gcongr
  refine (abs_sub _ _).trans ((add_le_add h0 (le_refl |profile d x|)).trans ?_)
  change K * (a + (d:ℝ)/12 * b) + |B * c| ≤ _ * (a+b+c)
  rw [abs_of_nonneg (mul_nonneg hB.le hc)]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem transfer (hb : SignedBound) (hj : HeatTraceComparison) (hd : 1 ≤ d)
    (hl : LaplaceTests d) (hβ : BetaTests d) (ha : Approximation d)
    (hY : ∀ i, IsFiniteVolOpen (Y i)) (hm : ∀ᶠ i in atTop, 0 < m i)
    (h : ∀ t : ℝ, 0 < t → Limit m (fun i => traceLoss (Y i) t) (Heat.trace.coeff t))
    (hσ : 0 < σ) (hE : 0 < E) :
    Limit m (fun i => deficit (Y i) σ E) (surfaceCoeff d σ / Real.sqrt E) := by
  obtain ⟨hp, hq⟩ := hβ σ E hσ hE
  have H (i : ℕ) := residual_pair (m := m) (Y := Y) (i := i) (hq _ (hY i)) hp
  have ht := (vanishes_of_approx ha hσ hE (residual_laplace hl hY h)
    (fun i => (H i).1) (residual_bound hb hj hd hY hm (h 6 (by norm_num)))).2
  simp_rw [fun i => (H i).2, mul_div_assoc (rieszNorm d σ E / σ)] at ht
  let z := rieszNorm d σ E / σ
  let a := surfaceCoeff d σ / Real.sqrt E
  have hz : z ≠ 0 := (div_pos (rieszNorm_pos _ hσ hE) hσ).ne'
  have ht' : Tendsto (fun i => z * (deficit (Y i) σ E / m i) - z*a) atTop (𝓝 0) := ht
  unfold Limit
  simpa only [sub_add_cancel, zero_add, mul_div_cancel_left₀ _ hz] using
    ((ht'.add_const (z*a)).div_const z)

end Moving
end Drum
end
