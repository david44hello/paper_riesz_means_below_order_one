-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialSchur

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
  {D : Form H} {x : V →ₗ[ℝ] H} {q : V → ℝ} {C : ℝ}

def move (x : V →ₗ[ℝ] H) (e : H) (δ : V →ₗ[ℝ] ℝ) := x + δ.smulRight e

theorem move_apply (x : V →ₗ[ℝ] H) (e : H) (δ : V →ₗ[ℝ] ℝ) (v : V) :
    move x e δ v = x v + δ v • e := rfl

def pay (D : Form H) (x : V →ₗ[ℝ] H) (e : H) (δ : V →ₗ[ℝ] ℝ) (c k : ℝ) (v : V) :=
  (δ v)^2/c - c * (D e (x v) + k * δ v / 2)^2

/-- A finite path, parameterized linearly by trial vectors. -/
inductive Path (D : Form H) : (V →ₗ[ℝ] H) → (V → ℝ) → ℝ → Prop
  | zero : Path D 0 0 0
  | push {x : V →ₗ[ℝ] H} {q : V → ℝ} {C : ℝ} (old : Path D x q C) (e : H) (he : D e e = 1)
      (δ : V →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
      Path D (move x e δ) (fun v => q v + pay D x e δ c 1 v) (C+c)

theorem D_add (hs : Sym D) {e : H} (he : D e e = 1) (y : H) (a : ℝ) :
    D (y+a • e) (y+a • e) = D y y + 2*a*D e y + a^2 := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he]
  rw [hs y e]
  ring

/-- Regularized positive end form with the real cost on all histories.
The map L gives the particular tested family inside the history variables. -/
def Realized (D : Form H) (x : V →ₗ[ℝ] H) (q r : V → ℝ) (C ε : ℝ) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (P : Pair E) (X : E →ₗ[ℝ] H) (L : V →ₗ[ℝ] E),
    (∀ y, D (X y) (X y) ≤ P.B y y) ∧ (∀ v, X (L v) = x v) ∧
    (∀ v, P.A (L v) (L v) = q v) ∧
    (∀ v, P.B (L v) (L v) = D (x v) (x v) + ε * r v) ∧
    phase (diagonal P) ≤ (1+ε)*C

theorem realized_zero (D : Form H) (ε : ℝ) :
    Realized D (0 : V →ₗ[ℝ] H) 0 0 0 ε := by
  let Z := Fin 0 → ℝ
  let P : Pair Z := ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,
    fun z hz => (hz (Subsingleton.elim _ _)).elim⟩
  refine ⟨Z,inferInstance,inferInstance,inferInstance,P,0,0,?_,?_,?_,?_,?_⟩
  · simp [P]
  · simp
  · simp [P]
  · simp [P]
  · have hn : IsEmpty (Idx Z) := by
      unfold Idx Z; simp
    simp [phase]

def growA (A : Form E) (l : E →ₗ[ℝ] ℝ) (c k : ℝ) : Form (E × ℝ) :=
  let p := LinearMap.fst ℝ E ℝ
  let s := LinearMap.snd ℝ E ℝ
  let z := l.comp p + (k/2) • s
  A.comp p p + c⁻¹ • s.smulRight s - c • z.smulRight z

def growB (B : Form E) (l : E →ₗ[ℝ] ℝ) (k : ℝ) : Form (E × ℝ) :=
  let p := LinearMap.fst ℝ E ℝ
  let s := LinearMap.snd ℝ E ℝ
  let z := l.comp p
  B.comp p p + z.smulRight s + s.smulRight z + k • s.smulRight s

theorem growA_eq (A : Form E) (l : E →ₗ[ℝ] ℝ) (c k : ℝ) (x y : E × ℝ) :
    growA A l c k x y = A x.1 y.1 + x.2*y.2/c -
      c*(l x.1+k*x.2/2)*(l y.1+k*y.2/2) := by
  simp [growA,LinearMap.BilinForm.comp_apply]; ring

theorem growB_eq (B : Form E) (l : E →ₗ[ℝ] ℝ) (k : ℝ) (x y : E × ℝ) :
    growB B l k x y = B x.1 y.1 + l x.1*y.2 + x.2*l y.1 + k*x.2*y.2 := by
  simp [growB,LinearMap.BilinForm.comp_apply]; ring

theorem realized_push {ε c : ℝ} {r : V → ℝ}
    (hs : Sym D) (hp : Pos D) (hε : 0 < ε) (old : Realized D x q r C ε)
    {e : H} (he : D e e = 1) (δ : V →ₗ[ℝ] ℝ) (hc : 0 < c) :
    Realized D (move x e δ) (fun v => q v + pay D x e δ c (1+ε) v)
      (fun v => r v + (δ v)^2) (C+c) ε := by
  obtain ⟨F,hF,hM,hfin,P,X,L,hle,hx,ha,hb,hφ⟩ := old
  let l := (D e).comp X
  let k := 1+ε
  let B := growB P.B l k
  let Y := move (X.comp (LinearMap.fst ℝ F ℝ)) e (LinearMap.snd ℝ F ℝ)
  have heq (y : F × ℝ) : B y y =
      D (Y y) (Y y) + (P.B y.1 y.1 - D (X y.1) (X y.1)) + ε*y.2^2 := by
    rw [show Y y = X y.1 + y.2 • e by rfl,D_add hs he]
    unfold B
    rw [growB_eq]
    simp only [l,k,LinearMap.comp_apply]; ring
  have hpb : Pos B := by
    intro y hy
    by_cases hz : y.2 = 0
    · have hne : y.1 ≠ 0 := fun hh => hy (Prod.ext hh hz)
      simpa [B,growB_eq,hz] using P.pb _ hne
    rw [heq]
    exact add_pos_of_nonneg_of_pos (add_nonneg (pos_nonneg hp _) (sub_nonneg.mpr (hle _)))
      (mul_pos hε (sq_pos_of_ne_zero hz))
  let Q : Pair (F × ℝ) := {
    A := growA P.A l c k
    B := B
    sa := fun y z => by rw [growA_eq,growA_eq,P.sa y.1 z.1];ring
    sb := fun y z => by unfold B; rw [growB_eq,growB_eq,P.sb y.1 z.1];ring
    pb := hpb
  }
  have step : Step P Q l c k :=
    ⟨hc,by unfold k; positivity,growA_eq _ _ _ _,growB_eq _ _ _⟩
  have hY (v) : Y ((L.prod δ) v) = move x e δ v := by
    change X (L v) + δ v • e = _
    rw [hx,move_apply]
  refine ⟨F × ℝ,inferInstance,inferInstance,inferInstance,Q,Y,L.prod δ,
    fun y => ?_,hY,fun v => ?_,fun v => ?_,?_⟩
  · change _ ≤ B y y
    rw [heq]
    linarith [hle y.1,mul_nonneg hε.le (sq_nonneg y.2)]
  · rw [step.nextA]
    simp only [LinearMap.prod_apply,Function.prod,l,LinearMap.comp_apply,hx,ha,pay,k]
    ring
  · change B _ _ = _
    rw [heq,hY]
    simp only [LinearMap.prod_apply,Function.prod,hx,hb]
    ring
  · have h := Step.increment step (diagonal P) (diagonal Q)
    unfold k at h;linarith

end Flow

end Axial
end Drum
end
