-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialMetric

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

variable {V H G Y : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {n : ℕ}

def mid (u v : H) : H := (1/2:ℝ) • (u+v)

/-- A Bessel list has synthesis norm at most one. -/
def Short {m : ℕ} (f : Fin m → G) :=
  ∀ a : Fin m → ℝ, ‖∑ i, a i • f i‖^2 ≤ ∑ i, (a i)^2

/-- Column bound on weighted lists. No division on the frequency sphere
and no extension of an unbounded reciprocal multiplier are required. -/
def FrameBound {X : Type} [AddCommGroup X] [Module ℝ X]
    (A : X →ₗ[ℝ] G) (B : X →ₗ[ℝ] Y) (c : ℝ) : Prop :=
  ∀ m (f : Fin m → X), Short (A ∘ f) → ∑ i, ‖B (f i)‖^2 ≤ c

theorem frame_ker (A : V →ₗ[ℝ] G) (B : V →ₗ[ℝ] Y)
    {c : ℝ} (h : FrameBound A B c) {v : V} (hv : A v = 0) : B v = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let t := (|c|+1)/‖B v‖
  have ht : 0 < t := by unfold t; positivity
  have hf : Short (A ∘ (fun _ : Fin 1 => t • v)) := by
    intro a
    simp [hv,sq_nonneg]
  have hh := h 1 (fun _ => t • v) hf
  simp only [Fin.sum_univ_one,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show t * ‖B v‖ = |c|+1 from div_mul_cancel₀ _ hp.ne'] at hh
  nlinarith [le_abs_self c,abs_nonneg c]

def metric (P : Exterior H) (S : H →ₗ[ℝ] G) (ρ : ℝ) : LinearMap.BilinForm ℝ H :=
  let L := S.comp P.R
  LinearMap.compl₂ ((innerₗ G).comp L) L + ρ • LinearMap.compl₂ ((innerₗ H).comp P.R) P.R

theorem metric_eval (P : Exterior H) (S : H →ₗ[ℝ] G) (ρ : ℝ) (u v : H) :
    metric P S ρ u v = ⟪S (P.R u),S (P.R v)⟫ + ρ * ⟪P.R u,P.R v⟫ := rfl

theorem metric_pos (P : Exterior H) (S : H →ₗ[ℝ] G) {ρ : ℝ} (hρ : 0 < ρ)
    {u : H} (hu : u ≠ 0) : 0 < metric P S ρ u u := by
  rw [metric_eval,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,P.norm_R]
  have := norm_pos_iff.mpr hu
  positivity

theorem metric_pullback (P : Exterior H) (S : H →ₗ[ℝ] G) (ρ : ℝ) (u v : H) :
    metric P S ρ (P.A u) (P.A v) = ⟪S u,S v⟫ + ρ * ⟪u,v⟫ := by
  rw [metric_eval,P.R_A,P.R_A]

def Normal (D : LinearMap.BilinForm ℝ H) {m : ℕ} (f : Fin m → H) :=
  ∀ i j, D (f i) (f j) = if i = j then 1 else 0

theorem normal_sum {D : LinearMap.BilinForm ℝ H} {m : ℕ} {f : Fin m → H}
    (hf : Normal D f) (a : Fin m → ℝ) :
    D (∑ i, a i • f i) (∑ i, a i • f i) = ∑ i, (a i)^2 := by
  unfold Normal at hf
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hf]
  simp [mul_ite,sq]

theorem metric_short (P : Exterior H) (S : H →ₗ[ℝ] G) {ρ : ℝ} (hρ : 0 < ρ)
    {m : ℕ} {f : Fin m → H} (hf : Normal (metric P S ρ) f) :
    Short (fun i => S (P.R (f i))) := by
  intro a
  rw [← normal_sum hf a,metric_eval,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp only [map_sum,map_smul]
  exact le_add_of_nonneg_right (by positivity)

theorem card_frame {X : Submodule ℝ H} [FiniteDimensional ℝ X] {m : ℕ} {f : Fin m → H}
    (hf : Orthonormal ℝ f) (hx : ∀ i, f i ∈ X) : m ≤ Module.finrank ℝ X := by
  let g : Fin m → X := fun i => ⟨f i,hx i⟩
  have hi : LinearIndependent ℝ g := LinearIndependent.of_comp X.subtype hf.linearIndependent
  simpa using hi.fintype_card_le_finrank

theorem metric_frame (P : Exterior H) (S : H →ₗ[ℝ] G) (B : G →ₗ[ℝ] H)
    {X : Submodule ℝ H} [FiniteDimensional ℝ X] {t c ρ : ℝ}
    (ht : SquareBound B t) (hc : SquareBound (P.M.comp B) c) (hρ : 0 < ρ)
    {m : ℕ} {f : Fin m → H} (hf : Orthonormal ℝ f) (hx : ∀ i, f i ∈ X)
    (hadj : ∀ i z, ⟪S (P.R (f i)),z⟫ = ⟪P.R (f i),B z⟫) :
    ∑ i, metric P S ρ (f i) (f i) ≤ t + 2*c + 3*ρ*Module.finrank ℝ X := by
  simp only [metric_eval,real_inner_self_eq_norm_sq, Finset.sum_add_distrib]
  refine add_le_add (metric_trace P S B ht hc hf hadj) ?_
  calc
    _ ≤ ∑ _ : Fin m, ρ*3 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hρ.le
      simpa [hf.1 i] using P.norm_R_le (f i)
    _ = 3*ρ*m := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_frame hf hx)) (by positivity)

def action (h : ℝ) (D : LinearMap.BilinForm ℝ H) (Z₀ Z₁ : H →ₗ[ℝ] Y) (x y w : H) :=
  ‖y-x‖^2 / h - h * (2 * D (mid x y) w - ‖w‖^2 +
    ‖Z₀ (mid x y)‖^2 + 3 * ‖Z₁ (mid x y)‖^2)

/-- Own finite transfer step, motivated by the proof on pp. 6–8 of Phase.
The statement of Proposition 2.3 does not supply this assertion.
Only finite Euclidean spaces at the cuts are relevant. The auxiliary
witness w tests the square of the metric at the midpoint by duality. -/
def FinitePhase : Prop :=
  ∀ {V H Y : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {n : ℕ} (h : ℝ), 0 < h →
    ∀ (D : LinearMap.BilinForm ℝ H), (∀ x y, D x y = D y x) → (∀ x, x ≠ 0 → 0 < D x x) →
    ∀ (X : Fin n → Submodule ℝ H), (∀ i, FiniteDimensional ℝ (X i)) →
    ∀ (Z₀ Z₁ : Fin n → H →ₗ[ℝ] Y) (a b : Fin n → ℝ),
    (∀ i m (f : Fin m → H), Orthonormal ℝ f → (∀ j, f j ∈ X i) →
      ∑ j, D (f j) (f j) ≤ a i) →
    (∀ i m (f : Fin m → H), Normal D f → (∀ j, f j ∈ X i) →
      ∑ j, (‖Z₀ i (f j)‖^2 + 3 * ‖Z₁ i (f j)‖^2) ≤ b i) →
    ∀ (x : Fin (n+1) → V →ₗ[ℝ] H) (w : Fin n → V →ₗ[ℝ] H),
    x 0 = 0 → x (Fin.last n) = 0 →
    (∀ i v, x i.castSucc v ∈ X i ∧ x i.succ v ∈ X i ∧ w i v ∈ X i) →
    (∀ v : V, v ≠ 0 →
      (∑ i, action h D (Z₀ i) (Z₁ i) (x i.castSucc v) (x i.succ v) (w i v)) < 0) →
    π * Module.finrank ℝ V ≤ ∑ i, h * (a i + b i)

end Axial
end Drum
end
