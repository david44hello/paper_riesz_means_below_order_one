-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Defs.Claims
public import Drum.Proofs.Variational
public import Drum.Proofs.LocalRanksRiemann

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace LocalRanks
variable {d : ℕ} {U : Set (Euc d)} {k x : ℝ}


variable {b ε : ℝ}

/-- A record on the whole interval, approached on the right by higher values.
This right-hand condition accounts for eigenvalues at the upper endpoint. -/
def Rising (f : ℝ → ℝ) (b t : ℝ) : Prop :=
  (∀ s ∈ Set.Icc 0 t, f s ≤ f t) ∧
  ∀ u : ℝ, t < u → ∃ s ∈ Set.Ioc t (min b u), f t < f s


theorem first_crossing {f : ℝ → ℝ} {a z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hlo : ∀ t ∈ Set.Icc 0 a, f t < z)
    (hhi : z < f b) : ∃ t ∈ Set.Icc a b, Rising f b t ∧ f t = z := by
  let S := Set.Icc 0 b ∩ f ⁻¹' Set.Ioi z
  have hb : b ∈ S := ⟨⟨(ha.le.trans hab),le_rfl⟩,hhi⟩
  have hn : S.Nonempty := ⟨b,hb⟩
  have hl : a ∈ lowerBounds S := by
    intro s hs
    exact le_of_not_gt fun h => (hlo s ⟨hs.1.1,h.le⟩).not_ge (le_of_lt hs.2)
  have hbdd : BddBelow S := ⟨a,hl⟩
  let t := sInf S
  have ht : a ≤ t := le_csInf hn hl
  have htb : t ≤ b := csInf_le hbdd hb
  have ht0 := ha.trans_le ht
  have hz : z ≤ f t := by
    have hc := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := z))
    have hsub : S ⊆ Set.Icc 0 b ∩ f ⁻¹' Set.Ici z :=
      fun _ h => ⟨h.1,le_of_lt h.2⟩
    exact (closure_minimal hsub hc (csInf_mem_closure hn hbdd)).2
  have ht' : f t = z := by
    apply le_antisymm _ hz
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := exists_between h
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht0.le
      (hf.mono (Set.Icc_subset_Icc le_rfl htb))
      (show w ∈ Set.Icc (f 0) (f t) from
        ⟨((hlo 0 ⟨le_rfl,ha.le⟩).trans hw).le,hw'.le⟩)
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans htb⟩,show z < f u by rwa [hu']⟩
    have heq : u = t := le_antisymm hu.2 (csInf_le hbdd huS)
    exact hw'.ne (hu'.symm.trans (congrArg f heq))
  refine ⟨t,⟨ht,htb⟩,⟨?_,?_⟩,ht'⟩
  · intro s hs
    by_contra! h
    have hsS : s ∈ S := ⟨⟨hs.1,hs.2.trans htb⟩,show z < f s by rwa [← ht']⟩
    exact h.ne (congrArg f (le_antisymm (csInf_le hbdd hsS) hs.2))
  intro u hu
  obtain ⟨s,hs,hsu⟩ := exists_lt_of_csInf_lt hn hu
  have h : f t < f s := ht'.trans_lt hs.2
  exact ⟨s,⟨lt_of_le_of_ne (csInf_le hbdd hs) (fun heq => h.ne (congrArg f heq)),
    le_min hs.1.2 hsu.le⟩,h⟩



theorem rich_rising {f : ℝ → ℝ} {a c l w : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hf : ContinuousOn f (Set.Icc 0 b))
    (hlo : ∀ t ∈ Set.Icc 0 a, f t ≤ l)
    (hhi : l + w * c ≤ f b)
    (hslope : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc t b, f u - f t ≤ c * (u - t)) :
    Rich {t | t ∈ Set.Icc a b ∧ Rising f b t} w := by
  refine ⟨fun t => f t / c, l / c, f b / c, ?_, ?_, ?_⟩
  · rw [← sub_div, le_div_iff₀ hc]
    linarith
  · intro z hz
    have h1 := (div_lt_iff₀ hc).mp hz.1
    have h2 := (lt_div_iff₀ hc).mp hz.2
    obtain ⟨t,ht,hr,he⟩ := first_crossing ha hab hf (fun t ht => (hlo t ht).trans_lt h1) h2
    exact ⟨t,⟨ht,hr⟩,(div_eq_iff hc.ne').mpr he⟩
  have h : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → Rising f b y →
      x ≤ y → |f x / c - f y / c| ≤ |x - y| := by
    intro x y hx hy hrec hxy
    have h1 := hrec.1 x ⟨ha.le.trans hx.1,hxy⟩
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) hc.le),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), div_le_iff₀ hc, mul_comm]
    exact hslope x hx y ⟨hxy,hy.2⟩
  intro x hx y hy
  rcases le_total x y with hxy|hyx
  · exact h x y hx.1 hy.1 hy.2 hxy
  rw [abs_sub_comm, abs_sub_comm x]
  exact h y x hy.1 hx.1 hx.2 hyx

theorem rich_scale {B : Set ℝ} {N w : ℝ} (hN : 0 < N) (h : Rich B w) :
    Rich ((fun t => t * N) '' B) (w * N) := by
  obtain ⟨v,l,u,ht,hcov,hl⟩ := h
  refine ⟨fun x => v (x / N) * N, l * N, u * N, ?_, ?_, ?_⟩
  · rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right ht hN.le
  · intro z hz
    obtain ⟨t,ht',he⟩ := hcov (show z / N ∈ Set.Ioo l u from
      ⟨(lt_div_iff₀ hN).mpr hz.1, (div_lt_iff₀ hN).mpr hz.2⟩)
    refine ⟨_,⟨t,ht',rfl⟩,?_⟩
    dsimp only
    rw [mul_div_cancel_right₀ _ hN.ne', he, div_mul_cancel₀ _ hN.ne']
  rintro _ ⟨t,ht',rfl⟩ _ ⟨s,hs',rfl⟩
  dsimp only
  rw [mul_div_cancel_right₀ _ hN.ne', mul_div_cancel_right₀ _ hN.ne',
    ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hN]
  exact mul_le_mul_of_nonneg_right (hl _ ht' _ hs') hN.le


def profile (d : ℕ) (t : ℝ) := t ^ (1 + 1 / (d : ℝ))

theorem profile_mono (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    profile d s ≤ profile d t := Real.rpow_le_rpow hs hst (by positivity)

theorem profile_slope (hd : 2 ≤ d) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hub : u ≤ b) :
    profile d u - profile d t ≤ 3 / 2 * b ^ (1 / (d : ℝ)) * (u - t) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu := ht.trans_le htu
  let p := 1 + 1 / (d : ℝ)
  have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  have hp' : p ≤ 3 / 2 := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd'
    unfold p
    linarith
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ t / u - 1 by linarith [div_pos ht hu]) hp
  rw [show 1 + (t / u - 1) = t / u by ring, Real.div_rpow ht.le hu.le,
    le_div_iff₀ (Real.rpow_pos_of_pos hu _)] at h
  have hh : u ^ p - t ^ p ≤ p * u ^ (1 / (d : ℝ)) * (u - t) := by
    apply sub_le_iff_le_add.mpr
    apply le_trans _ (add_le_add_right h _)
    conv_lhs => rw [show p = 1 + 1 / (d : ℝ) from rfl, Real.rpow_add hu, Real.rpow_one]
    rw [show u ^ p = u * u ^ (1 / (d : ℝ)) by unfold p; rw [Real.rpow_add hu,Real.rpow_one]]
    apply le_of_eq
    field_simp
    ring
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hp' (Real.rpow_le_rpow hu.le hub (by positivity))
      (Real.rpow_pos_of_pos hu _).le (by norm_num)) (sub_nonneg.mpr htu))

/-- A uniform bound on the order-one excess and an upper increment estimate
suffice. We do not need to differentiate a running maximum. -/
theorem rich_curve (hd : 2 ≤ d) (hb : 1 < b) (hε : 0 < ε) (he : ε < 1 / 2)
    {H : ℝ → ℝ} (hcont : ContinuousOn H (Set.Icc 0 b))
    (hcl : ∀ t ∈ Set.Icc 0 b, |H t - profile d t| ≤
      ε * (b - 1) * b ^ (1 / (d : ℝ)) / 64)
    (hup : ∀ t ∈ Set.Icc 1 b, ∀ u ∈ Set.Icc t b,
      H u - H t ≤ 64 * (profile d u - profile d t)) :
    Rich {t | t ∈ Set.Icc (leftEdge b) b ∧
      Rising (fun t => H t - (1 - ε / 8) * profile d t) b t} (ε * (b - 1) / 1280) := by
  have h1 : 1 < leftEdge b := by unfold leftEdge; linarith
  have ha : 0 < leftEdge b := by linarith
  have hab : leftEdge b ≤ b := by unfold leftEdge; linarith
  have hb' : 0 < b := by linarith
  have hpow := Real.rpow_pos_of_pos hb' (1 / (d : ℝ))
  let err := ε * (b - 1) * b ^ (1 / (d : ℝ)) / 64
  apply rich_rising (f := fun t => H t - (1 - ε / 8) * profile d t) ha hab (show 0 < 96 * b ^ (1 / (d : ℝ)) by positivity)
    (hcont.sub (continuousOn_const.mul (Real.continuous_rpow_const (by positivity)).continuousOn))
    (l := ε / 8 * profile d (leftEdge b) + err)
  · intro t ht
    have ht' := (abs_le.mp (hcl t ⟨ht.1, ht.2.trans hab⟩)).2
    have hm := mul_le_mul_of_nonneg_left (profile_mono d ht.1 ht.2) hε.le
    unfold err
    linarith only [ht', hm]
  · have h := (abs_le.mp (hcl b ⟨hb'.le,le_rfl⟩)).1
    have hl : (b - leftEdge b) * b ^ (1 / (d : ℝ)) ≤ profile d b - profile d (leftEdge b) := by
      unfold profile
      rw [Real.rpow_add hb', Real.rpow_add ha, Real.rpow_one, Real.rpow_one]
      linarith only [mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha.le hab (by positivity : (0 : ℝ) ≤ 1 / d)) ha.le]
    have hpos := mul_pos (mul_pos hε (sub_pos.mpr hb)) hpow
    unfold err
    unfold leftEdge at hl ⊢
    linarith only [h, mul_le_mul_of_nonneg_left hl hε.le, hpos]
  · intro t ht u hu
    have ht' := ha.trans_le ht.1
    have h := hup t ⟨h1.le.trans ht.1,ht.2⟩ u hu
    have hmul := mul_nonneg (show 0 ≤ 1 - ε / 8 by linarith)
      (sub_nonneg.mpr (profile_mono d ht'.le hu.1))
    linarith only [h, hmul, profile_slope hd ht' hu.1 hu.2]



end LocalRanks


end Drum
end
