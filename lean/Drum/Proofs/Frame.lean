-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Envelope
public import Drum.Proofs.ObstacleTrialSpectral

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Barrier
open ObstacleTrial

variable {d : ℕ} {S U K : Set (Euc d)} {v w : ℕ → Euc d → ℝ} {f g : Euc d → ℝ}

/-- The space of real square-integrable functions vanishing off the open set,
using representatives extended by zero. -/
def OnSet (S : Set (Euc d)) (f : Euc d → ℝ) := MemLp f 2 ∧ ∀ x ∉ S, f x = 0

theorem OnSet.enlarge (hf : OnSet U f) (hs : U ⊆ S) : OnSet S f :=
  ⟨hf.1, fun x h => hf.2 x (fun hx => h (hs hx))⟩

theorem OnSet.sub (hf : OnSet S f) (hg : OnSet S g) : OnSet S (f - g) :=
  ⟨hf.1.sub hg.1, fun x h => by simp [hf.2 x h, hg.2 x h]⟩

theorem OnSet.finite (I : Finset ℕ) (c : ℕ → ℝ)
    (hv : ∀ i ∈ I, OnSet S (v i)) : OnSet S (∑ i ∈ I, c i • v i) := by
  constructor
  · exact memLp_finsetSum' I fun i hi => (hv i hi).1.const_smul (c i)
  · intro x hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by simp [(hv i hi).2 x hx]

theorem inner_flip (f g : Euc d → ℝ) : l2Inner f g = l2Inner g f := by
  unfold l2Inner
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem inner_self (f : Euc d → ℝ) : l2Inner f f = mass f := by
  simp [l2Inner, mass, sq]

theorem inner_sum {I : Finset ℕ} (hf : MemLp f 2) (hv : ∀ i ∈ I, MemLp (v i) 2)
    (c : ℕ → ℝ) :
    l2Inner f (∑ i ∈ I, c i • v i) = ∑ i ∈ I, c i * l2Inner f (v i) := by
  have h (j) (hj : j ∈ I) : Integrable (fun x => c j * (f x * v j x)) :=
    (hf.integrable_mul (hv j hj)).const_mul _
  unfold l2Inner
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum I h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inner_sub {u : Euc d → ℝ} (hu : MemLp u 2) (hf : MemLp f 2) (hg : MemLp g 2) :
    l2Inner u (f - g) = l2Inner u f - l2Inner u g := by
  unfold l2Inner
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (hu.integrable_mul hf) (hu.integrable_mul hg)

def low (U : Set (Euc d)) := Finset.range (strictCount U (1/2))

/-- A finite group of Dirichlet modes below the cutoff. This formulation
also permits an empty open set. -/
structure LowModes (U : Set (Euc d)) (w : ℕ → Euc d → ℝ) : Prop where
  onSet : ∀ i ∈ low U, OnSet U (w i)
  orth : ∀ i ∈ low U, ∀ j ∈ low U, l2Inner (w i) (w j) = if i = j then 1 else 0

theorem LowModes.proj_mem (hw : LowModes U w) (f : Euc d → ℝ) :
    OnSet U (proj U w f) := OnSet.finite (low U) _ hw.onSet

theorem LowModes.proj_pair (hw : LowModes U w) (hf : MemLp f 2) (g : Euc d → ℝ) :
    l2Inner f (proj U w g) = ∑ i ∈ low U, l2Inner g (w i) * l2Inner f (w i) :=
  inner_sum hf (fun i hi => (hw.onSet i hi).1) _

theorem LowModes.proj_coord (hw : LowModes U w) (f : Euc d → ℝ) {i : ℕ} (hi : i ∈ low U) :
    l2Inner (proj U w f) (w i) = l2Inner f (w i) := by
  rw [inner_flip, hw.proj_pair (hw.onSet _ hi).1]
  apply Finset.sum_eq_single_of_mem i hi
    (fun j hj hji => by rw [hw.orth i hi j hj, if_neg (Ne.symm hji), mul_zero]) |>.trans
  rw [hw.orth i hi i hi, if_pos rfl, mul_one]

theorem LowModes.proj_squares (hw : LowModes U w) (f : Euc d → ℝ) :
    mass (proj U w f) = ∑ i ∈ low U, l2Inner f (w i) ^ 2 := by
  rw [← inner_self, hw.proj_pair (hw.proj_mem f).1]
  exact Finset.sum_congr rfl fun i hi => by rw [hw.proj_coord f hi, sq]

theorem LowModes.pythagoras (hw : LowModes U w) (hf : MemLp f 2) :
    mass (f - proj U w f) + mass (proj U w f) = mass f := by
  have hg := (hw.proj_mem f).1
  have he : l2Inner f (proj U w f) = mass (proj U w f) := by
    rw [hw.proj_pair hf, hw.proj_squares]
    simp [sq]
  rw [← inner_self, inner_sub (hf.sub hg) hf hg, inner_flip _ f, inner_flip _ (proj U w f),
      inner_sub hf hf hg, inner_sub hg hf hg, inner_flip (proj U w f) f, he, inner_self, inner_self]
  ring

theorem LowModes.symmetric (hw : LowModes U w) (hf : MemLp f 2) (hg : MemLp g 2) :
    l2Inner f (proj U w g) = l2Inner g (proj U w f) := by
  rw [hw.proj_pair hf, hw.proj_pair hg]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The trace on the smaller space uses only its low modes, with no
assumption on the number of high modes. -/
theorem low_riesz (hd : 1 ≤ d) (hu : IsOpen U) (hf : volume U < ⊤) :
    riesz U 1 (1/2) = ∑ i ∈ low U, (1/2 - dirichletEig0 U i) := by
  rcases U.eq_empty_or_nonempty with h | h
  · simp [h, low, strictCount, riesz, rieszMean]
  exact ObstacleTrial.riesz_one hd ⟨hu, hu.measure_pos volume h, hf⟩ _

/-- Apply the trace identity to an arbitrary complete real eigenbasis of S
and an orthonormal set of low modes from the smaller domain. -/
theorem low_trace (hd : 1 ≤ d) (hu : IsOpen U) (hf : volume U < ⊤)
    (hw : LowModes U w)
    (ha : ∀ i ∈ low U, HasSum (fun j => l2Inner (v j) (w i) ^ 2) 1)
    (he : ∀ i ∈ low U, HasSum (fun j => dirichletEig0 S j * l2Inner (v j) (w i) ^ 2)
      (dirichletEig0 U i)) :
    HasSum (fun j => (1/2 - dirichletEig0 S j) * mass (proj U w (v j))) (riesz U 1 (1/2)) := by
  rw [low_riesz hd hu hf]
  simp_rw [hw.proj_squares, Finset.mul_sum]
  apply hasSum_sum
  intro i hi
  have h := ((ha i hi).mul_left (1/2)).sub (he i hi)
  simpa only [mul_one, sub_mul] using h

/-- The weighted spectral series for the squared form norm on S. -/
def FormSum (S : Set (Euc d)) (v : ℕ → Euc d → ℝ) (g : Euc d → ℝ) (a : ℝ) :=
  HasSum (fun j => (1 + dirichletEig0 S j) * l2Inner (v j) g ^ 2) a

/-- Smooth core recovery of a single error, preserving the larger mode on
the compact subset of the removed part. -/
def ScalarRecovery (S U : Set (Euc d)) (v w : ℕ → Euc d → ℝ) : Prop :=
  ∀ j, ∃ E : ℝ, FormSum S v (v j - proj U w (v j)) E ∧
    ∀ K : Set (Euc d), IsCompact K → K ⊆ S \ U → ∀ ε : ℝ, 0 < ε →
    ∃ g ∈ testFunctions S, (∀ x ∈ K, g x = v j x) ∧ mass g + energy g ≤ E + ε

theorem errors_of_scalar (hr : ScalarRecovery S U v w) : ApproximateErrors S U v w := by
  intro I
  choose A ha hb using hr
  refine ⟨∑ i ∈ I, A i, ?_, ?_⟩
  · simp_rw [Finset.mul_sum]
    exact hasSum_sum fun i _ => ha i
  intro K hK hKU ε hε
  let δ := ε / (2 * (I.card + 1:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  choose g hg heq hcost using fun i => hb i K hK hKU δ hd
  have hmem (i) (_ : i ∈ I) : g i ∈ testFunctions Set.univ :=
    ⟨(hg i).1, (hg i).2.1, subset_univ _⟩
  obtain ⟨f,hf,hpoint,hbound⟩ := exists_envelope hK hmem hd
  refine ⟨f,hf,fun x hx => ⟨(hpoint x hx).1,?_⟩,hbound.trans ?_⟩
  · have hxg : sqSum I g x = ∑ i ∈ I, (v i x)^2 :=
      Finset.sum_congr rfl fun i _ => by rw [heq i x hx]
    rw [← hxg]
    exact (hpoint x hx).2
  · have hc := Finset.sum_le_sum (s := I) (fun i _ => hcost i)
    have hsplit : (∑ i ∈ I, (A i + δ)) = (∑ i ∈ I, A i) + I.card * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit] at hc
    have he : 2 * (I.card + 1 : ℝ) * δ = ε := by
      unfold δ
      field_simp
    linarith

/-- Parseval, zero extension of the smaller form domain, the diagonal
heat expansion and scalar recovery. In particular there is no capacity or
truncated half-space estimate in these conditions. -/
structure BasisPair (D : ℝ → Euc d → ℝ) (S U : Set (Euc d))
    (v w : ℕ → Euc d → ℝ) : Prop where
  modes : Modes S v
  smaller : LowModes U w
  support : ∀ i, OnSet S (v i)
  complete : ∀ f, OnSet S f → HasSum (fun j => l2Inner (v j) f ^ 2) (mass f)
  restricted : ∀ i ∈ low U, HasSum (fun j => dirichletEig0 S j * l2Inner (v j) (w i)^2)
    (dirichletEig0 U i)
  heat : ∀ t : ℝ, 0 < t → ∀ x ∈ S,
    HasSum (fun j => Real.exp (-t * dirichletEig0 S j) * v j x ^ 2) (D t x)
  recovery : ScalarRecovery S U v w

def BasisInput (D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S U : Set (Euc d), IsFiniteVolOpen S → IsOpen U → U ⊆ S →
    ∃ v w : ℕ → Euc d → ℝ, BasisPair (D d S) S U v w

theorem frame_of_basis {D : ∀ d : ℕ, Set (Euc d) → ℝ → Euc d → ℝ}
    (hb : BasisInput D) : FrameInput D := by
  intro d hd S U hS hU hsub
  obtain ⟨v,w,b⟩ := hb d hd S U hS hU hsub
  have hP (j) := (b.smaller.proj_mem (v j)).enlarge hsub
  refine ⟨v,w, ⟨b.heat,?_,?_,fun j => b.complete _ (hP j),
    fun i => b.complete _ ((b.support i).sub (hP i)),?_⟩, errors_of_scalar b.recovery⟩
  · exact fun j => (b.smaller.pythagoras (b.modes.lp j)).trans (b.modes.normal j)
  · refine low_trace (by omega : 1 ≤ d) hU ((measure_mono hsub).trans_lt hS.2.2)
      b.smaller ?_ b.restricted
    intro i hi
    have hq : mass (w i) = 1 := by
      rw [← inner_self, b.smaller.orth i hi i hi, if_pos rfl]
    exact hq ▸ b.complete _ ((b.smaller.onSet _ hi).enlarge hsub)
  · intro j i
    rw [inner_sub (b.modes.lp j) (b.modes.lp i) (hP i).1, b.modes.orth,
      b.smaller.symmetric (b.modes.lp j) (b.modes.lp i)]

end Barrier

end Drum
end
