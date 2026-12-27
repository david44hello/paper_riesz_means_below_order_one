-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialIndex

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

namespace Flow

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def θ (x : ℝ) := π/2 - Real.arctan x
theorem θ_pos (x : ℝ) : 0 < θ x := sub_pos.mpr (Real.arctan_lt_pi_div_two _)
theorem θ_lt (x : ℝ) : θ x < π := by unfold θ; linarith [Real.neg_pi_div_two_lt_arctan x]

def phase {P : Pair E} (D : Diag P) := ∑ i, θ (D.val i)

def part (x t : ℝ) := (Set.Ioo 0 x).indicator (fun _ => (1:ℝ)) t
def count {P : Pair E} (D : Diag P) (t : ℝ) := ∑ i, part (θ (D.val i)) t

theorem int_part (x : ℝ) : Integrable (part x) :=
  (integrableOn_const (by finiteness : volume (Ioo (0:ℝ) x) ≠ ⊤)).integrable_indicator
    measurableSet_Ioo

theorem integral_part {x : ℝ} (hx : 0 < x) : (∫ t, part x t) = x := by
  unfold part
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,Real.volume_real_Ioo,sub_zero,
    max_eq_left hx.le,smul_eq_mul,mul_one]

theorem int_count {P : Pair E} (D : Diag P) : Integrable (count D) :=
  integrable_finsetSum _ fun _ _ => int_part _

theorem integral_count {P : Pair E} (D : Diag P) : (∫ t, count D t) = phase D := by
  unfold count
  rw [integral_finsetSum _ (fun _ _ => int_part _)]
  exact Finset.sum_congr rfl fun i _ => integral_part (θ_pos _)

theorem count_eq {P : Pair E} (D : Diag P) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    count D t = ((D.below (Real.tan (π/2-t))).card:ℝ) := by
  have he (x : ℝ) : t ∈ Ioo 0 (θ x) ↔ x < Real.tan (π/2-t) := by
    rw [mem_Ioo,and_iff_right ht.1]
    conv_rhs => rw [← Real.arctan_strictMono.lt_iff_lt]
    rw [Real.arctan_tan (x := π/2-t) (by linarith [ht.2]) (by linarith [ht.1])]
    unfold θ; constructor <;> intro h <;> linarith
  unfold count part Diag.below
  simp only [Set.indicator,he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem count_zero {P : Pair E} (D : Diag P) {t : ℝ} (ht : t ∉ Ioo 0 π) : count D t = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold part
  exact indicator_of_notMem (show t ∉ Ioo 0 (θ (D.val i)) from
    fun h => ht ⟨h.1,h.2.trans (θ_lt _)⟩) _

theorem phase_bounds {F : Type} [AddCommGroup F] [Module ℝ F] {P : Pair E} {Q : Pair F}
    (D : Diag P) (D' : Diag Q) (h : ∀ s, (D.below s).card ≤ (D'.below s).card ∧
      (D'.below s).card ≤ (D.below s).card + 2) :
    0 ≤ phase D' - phase D ∧ phase D' - phase D ≤ 2*π := by
  have hi : ∀ t, count D t ≤ count D' t ∧ count D' t ≤ count D t + 2*part π t := by
    intro t
    by_cases ht : t ∈ Ioo 0 π
    · rw [count_eq D ht,count_eq D' ht,part,indicator_of_mem ht,mul_one]
      exact_mod_cast h _
    · simp [count_zero D ht,count_zero D' ht,part,ht]
  have hlo := integral_mono (int_count D) (int_count D') (fun t => (hi t).1)
  have hu := integral_mono (int_count D') ((int_count D).add ((int_part π).const_mul 2))
    (fun t => (hi t).2)
  rw [integral_count,integral_count] at hlo
  simp only [Pi.add_apply] at hu
  rw [integral_count,integral_add (int_count D) ((int_part π).const_mul 2),integral_count,
    integral_const_mul,integral_part pi_pos] at hu
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

theorem phase_lower {P : Pair E} (D : Diag P) {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s : ℝ) (L : V →ₗ[ℝ] E) (hn : ∀ v, v ≠ 0 → Negative P s (L v)) :
    θ s * Module.finrank ℝ V ≤ phase D := by
  calc
    _ ≤ θ s * (D.below s).card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.index_upper s L hn)) (θ_pos _).le
    _ = ∑ _i ∈ D.below s, θ s := by simp [mul_comm]
    _ ≤ ∑ i ∈ D.below s, θ (D.val i) :=
      Finset.sum_le_sum fun _ hi => sub_le_sub_left
        (Real.arctan_strictMono.monotone (D.mem_below.mp hi).le) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (θ_pos _).le

end Flow

end Axial
end Drum
end
