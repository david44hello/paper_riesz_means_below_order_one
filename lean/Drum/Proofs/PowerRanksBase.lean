-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.Scale
public import Drum.Proofs.PowerError

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace PowerRanks

/-- Section 6 capped_weight specialized to countGap. Here C is the
absolute, unscaled error bound (the same C as in capped_weight). -/
def CappedGap : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {σ z C : ℝ}, 0 < σ → σ < 1 → 0 < z → z < 1 → 0 ≤ C →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, -C ≤ countGap U t) →
    σ * (1-z) ^ (σ-1) * (weylConst 1 d * freq U 1 1) *
        (1 - 7 * (1-σ) * (∫ t in (0 : ℝ)..z, t ^ ((d : ℝ)/2) / (1-t))) -
      C * (1-σ) * (1-z) ^ σ ≤ weylConst σ d * freq U σ 1

/-- Exact statement of Section 6 cap_integral. -/
def LogCap : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    let ν := (d : ℝ) / 2
    let h := (ν + 1)⁻¹
    (∫ E in (0 : ℝ)..(1 - h/10), E ^ ν / (1-E)) < 1.934 + 0.234*h

/-- Blanchi, Theorem 1 with the gamma estimate following it. -/
def Blanchi : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {E : ℝ}, 0 < E →
      (dirichletCount U E : ℝ) ≤ 25 / 19 * (weylConst 0 d * vol U) * E ^ ((d : ℝ) / 2)

/-- Sums, Lemma 5.4 including the strict first-rank estimate. -/
def FirstRanks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    predict U 1 < dirichletEig0 U 0 ∧
    ∀ j : ℕ, j < d → predict U ((j : ℝ) + 1) ≤ dirichletEig0 U j

/-- Sums, Lemma 5.5, the six planar entries in the proof. -/
def PlaneTable : Prop :=
  ∀ {U : Set (Euc 2)}, IsFiniteVolOpen U → ∀ n : ℕ, 3 ≤ n → n ≤ 8 →
    2 * (n : ℝ) * (n + 1) + n < 4 * (weylConst 0 2 * vol U) *
      ∑ j ∈ Finset.range n, dirichletEig0 U j

/-- Sharp L¹ Poincaré inequality on the test core, a direct consequence of
the Euclidean isoperimetric inequality by coarea. -/
def Cheeger : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ v ∈ testFunctions U, (∫ x in U, v x) ≤
      volRadius U / d * ∫ x in U, Real.sqrt (gradSq v x)

variable {d : ℕ} {U : Set (Euc d)}

def h (d : ℕ) : ℝ := 2 / ((d : ℝ) + 2)
def M (U : Set (Euc d)) : ℝ := weylConst 0 d * vol U
def X (U : Set (Euc d)) : ℝ := h d * M U
def A (U : Set (Euc d)) : ℝ := weylConst 1 d * freq U 1 1
def G (U : Set (Euc d)) (σ : ℝ) : ℝ := discrete U σ 1 - riesz U σ 1
def coef (d : ℕ) (t : ℝ) : ℝ := 3 * ((d : ℝ) + 2) / (d : ℝ) ^ 2 * t ^ (2 / (d : ℝ))

theorem h_pos (d : ℕ) : 0 < h d := by unfold h; positivity
theorem h_le (hd : 2 ≤ d) : h d ≤ 1 / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [h, div_le_iff₀ (by positivity)]
  linarith

theorem M_pos (hU : IsFiniteVolOpen U) : 0 < M U :=
  mul_pos (weylConst_pos le_rfl d) hU.vol_pos

theorem X_pos (hU : IsFiniteVolOpen U) : 0 < X U := mul_pos (h_pos d) (M_pos hU)

theorem weyl_one (d : ℕ) : weylConst 1 d = h d * weylConst 0 d := by
  rw [Drum.weyl_one, h, show ((d : ℝ) / 2 + 1)⁻¹ = 2 / (d + 2) by field_simp]


theorem X_eq (U : Set (Euc d)) : X U = weylConst 1 d * vol U := by
  rw [weyl_one, mul_assoc]; rfl

theorem A_eq (U : Set (Euc d)) : A U = X U - riesz U 1 1 := by
  have hw := weylConst_pos (by norm_num : (0 : ℝ) ≤ 1) d
  rw [X_eq, A, freq, one_pow, Real.one_rpow, mul_one, mul_sub, mul_div_cancel₀ _ hw.ne']

theorem P_pos (hU : IsFiniteVolOpen U) {t : ℝ} (ht : 0 < t) : 0 < predict U t :=
  Real.rpow_pos_of_pos (div_pos ht (M_pos hU)) _

theorem P_mono (hU : IsFiniteVolOpen U) : MonotoneOn (predict U) (Ici 0) := by
  intro a ha b _ hab
  exact Real.rpow_le_rpow (div_nonneg ha (M_pos hU).le)
    (div_le_div_of_nonneg_right hab (M_pos hU).le) (by positivity)

theorem P_M (U : Set (Euc d)) (hU : IsFiniteVolOpen U) : predict U (M U) = 1 := by
  change (M U / M U) ^ (2 / (d : ℝ)) = 1
  rw [div_self (M_pos hU).ne', Real.one_rpow]

end PowerRanks
end Drum
end
