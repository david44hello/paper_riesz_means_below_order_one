-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Riesz means, ranks and boundary terms for Dirichlet drums

Each of the seventeen conclusions in version 2 is defined here. The named inputs for the conditional
results are stated separately in the Moving namespace.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Matrix Pointwise
open Classical

noncomputable section

namespace Drum

/-! ## 1. Euclidean geometry, volumes, and Weyl constants -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Volume `ω_d` of the open unit ball in `ℝ^d`. -/
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal

/-- Lebesgue measure `|U|` of a set `U ⊂ ℝ^d`, as a real number. -/
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal

/-- An open set `U ⊂ ℝ^d` of positive finite Lebesgue measure `0 < |U| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤

/-- A bounded open set `U ⊂ ℝ^d` of positive Lebesgue measure. -/
def IsBoundedPosOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ 0 < volume U

/-- Volume radius `R = (|U| / ω_d)^{1/d}` of a set `U ⊂ ℝ^d`. -/
def volRadius {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (vol U / unitBallVol d) ^ (1 / (d : ℝ))

/-- Open Euclidean ball `B_R` centered at `0` with the same volume as `U`. -/
def equalVolBall {d : ℕ} (U : Set (Euc d)) : Set (Euc d) :=
  Metric.ball (0 : Euc d) (volRadius U)

/-- Semiclassical constant `L_{γ,m} = Γ(1 + γ) / ((4π)^{m/2} Γ(1 + γ + m/2))`. -/
def weylConst (γ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + γ + (m : ℝ) / 2))

/-- Translate `U + y = {x : x - y ∈ U}`. -/
def translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) : Set (Euc d) :=
  {x : Euc d | x - y ∈ U}

/-- Dilation `r U = {x : r⁻¹ • x ∈ U}` for `r > 0`. -/
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}

/-! ## 2. Real Dirichlet test functions, variational eigenvalues, counts, and Riesz means -/

/-- Partial derivative `∂_i u(x)` along the `i`-th standard basis vector. -/
def pd {d : ℕ} (i : Fin d) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Squared Euclidean gradient norm `|∇u(x)|² = ∑_i (∂_i u(x))²`. -/
def gradSq {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2

/-- Squared `L²` norm `∫ |u|²`. -/
def mass {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, (u x) ^ 2

/-- Dirichlet energy `∫ |∇u|²`. -/
def energy {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, gradSq u x

/-- Real `L²` inner product `∫ u v`. -/
def l2Inner {d : ℕ} (u v : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, u x * v x

/-- `C_c^∞(U; ℝ)`: smooth real-valued functions with compact support contained in `U`. -/
def testFunctions {d : ℕ} (U : Set (Euc d)) : Submodule ℝ (Euc d → ℝ) where
  carrier := {u | ContDiff ℝ (∞ : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero,
    Eq.substr (p := fun s => s ⊆ U) (tsupport_zero (X := Euc d) (α := ℝ)) (Set.empty_subset U)⟩
  add_mem' := fun ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩ =>
    ⟨hu1.add hv1, hu2.add hv2, (tsupport_add _ _).trans (Set.union_subset hu3 hv3)⟩
  smul_mem' := fun c _ ⟨hu1, hu2, hu3⟩ =>
    ⟨contDiff_const.smul hu1, hu2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hu3⟩

/-- The `(k + 1)`-st Dirichlet eigenvalue `λ_{k+1}(U)` (0-indexed by `k : ℕ`) of `-Δ` on `U ⊂ ℝ^d`,
defined via the Courant–Fischer min-max principle on the real form core `C_c^∞(U)`. -/
def dirichletEig0 {d : ℕ} (U : Set (Euc d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- The `n`-th Dirichlet eigenvalue `λ_n(U)` (`n ≥ 1`), ordered nondecreasingly with multiplicity. -/
def dirichletEig {d : ℕ} (U : Set (Euc d)) (n : ℕ) : ℝ :=
  dirichletEig0 U (n - 1)

open Classical in
/-- Closed Dirichlet eigenvalue counting function `N_U(E) = #{n ≥ 1 : λ_n(U) ≤ E}`.
Empty sets have zero count. -/
def dirichletCount {d : ℕ} (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k : ℕ | dirichletEig0 U k ≤ E}

open Classical in
/-- Riesz mean `R_γ(U, z) = ∑_k (z - λ_{k+1}(U))_+^γ` for `γ > 0`. Empty sets contribute `0`. -/
def rieszMean {d : ℕ} (γ : ℝ) (U : Set (Euc d)) (z : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, (max (z - dirichletEig0 U k) 0) ^ γ

open Classical in
/-- Dirichlet heat trace `Tr e^{-t A_U} = ∑_k e^{-t λ_{k+1}(U)}`. Empty sets contribute `0`. -/
def heatTrace {d : ℕ} (U : Set (Euc d)) (t : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, Real.exp (-t * dirichletEig0 U k)

end Drum
end

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ}

/-- The strict count used only for the lower count bound. -/
def strictCount (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {j : ℕ | dirichletEig0 U j < E}

/-- Riesz sums, including the closed count at zero order. -/
def riesz (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  if σ = 0 then dirichletCount U E else rieszMean σ U E

def predict (U : Set (Euc d)) (x : ℝ) : ℝ :=
  (x / (weylConst 0 d * vol U)) ^ ((2 : ℝ) / d)

/-- The predictions are indexed by positive integers and counted with equality. -/
def discrete (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  if σ = 0 then (Set.ncard {j : ℕ | 1 ≤ j ∧ predict U j ≤ E} : ℝ)
  else ∑' j : ℕ, (max (E - predict U ((j : ℝ) + 1)) 0) ^ σ

/-- Deficits in volume units at energy E and at frequency k, respectively. -/
def deficit (U : Set (Euc d)) (σ E : ℝ) : ℝ :=
  vol U - riesz U σ E / (weylConst σ d * E ^ ((d : ℝ) / 2 + σ))

def freq (U : Set (Euc d)) (σ k : ℝ) : ℝ :=
  vol U - riesz U σ (k ^ 2) / (weylConst σ d * k ^ ((d : ℝ) + 2 * σ))

def countGap (U : Set (Euc d)) (E : ℝ) : ℝ :=
  weylConst 0 d * vol U * E ^ ((d : ℝ) / 2) - dirichletCount U E

def timeScale (d : ℕ) (σ k : ℝ) : ℝ := ((d : ℝ) + 2 * σ) / (12 * k ^ 2)

/-- The variational cost on the real smooth core of the Dirichlet form. -/
def cost (U : Set (Euc d)) (s : ℝ) (v : Euc d → ℝ) : ℝ :=
  (∫ x in U, (1 - v x) ^ 2) + s * energy v

/-- Infimum on the form core, equivalent by density to minimization on H¹₀. -/
def loss (U : Set (Euc d)) (s : ℝ) : ℝ :=
  sInf (cost U s '' (testFunctions U : Set (Euc d → ℝ)))

def traceLoss (U : Set (Euc d)) (t : ℝ) : ℝ :=
  vol U - (4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t

/-- Spectral measure of the constant one vector, characterized by its resolvent.
The measure is on nonnegative energies. -/
def Resolves (U : Set (Euc d)) (μ : Measure ℝ) : Prop :=
  μ Set.univ = volume U ∧ μ (Set.Iio 0) = 0 ∧
  ∀ s : ℝ, 0 < s → vol U - loss U s = ∫ z, (1 + s * z)⁻¹ ∂μ

/-- Heat-content loss from the scalar spectral measure of the constant vector.
Here the spectral theorem and uniqueness of the Stieltjes transform identify the measure. -/
def contentLoss (U : Set (Euc d)) (t : ℝ) : ℝ :=
  vol U - ∫ z, Real.exp (-t * z) ∂(Classical.epsilon (Resolves U))

def countConstant (d : ℕ) : ℝ :=
  12 + 32 * Real.sqrt (2 * (d : ℝ) / (d + 2))

def shiftGap (U : Set (Euc d)) (q : Euc d) : ℝ :=
  vol ((U \ translateSet U q) ∪ (translateSet U q \ U))

def transverseGap (U : Set (Euc d)) (e : Euc d) (E : ℝ) : ℝ :=
  sSup (shiftGap U '' {q | ⟪q, e⟫ = 0 ∧ ‖q‖ ≤ (Real.sqrt E)⁻¹})

/-- The dimension-free chord integral, with x = 2√u. -/
def chord (u : ℝ) : ℝ :=
  let x := 2 * Real.sqrt u
  3 / 4 * ∫ r in (0 : ℝ)..min 2 x,
    (r * (x - r) / x) * (2 - r * (x - r) / (2 + x - 2 * r))

def betaWeight (a w : ℝ) : ℝ :=
  w ^ ((3 : ℝ) / 2) * (1 - w) ^ ((a - 3) / 2)

def multiplier (a δ : ℝ) : ℝ :=
  1 - if a = 1 then chord (δ ^ 2 / 4)
  else (∫ w in (0 : ℝ)..1, chord (δ ^ 2 / (4 * w)) * betaWeight a w) /
    (∫ w in (0 : ℝ)..1, betaWeight a w)

/-- A finite family of disjoint nonempty integer intervals, all in [lo,hi].
The last conjunct uses the size of the union. -/
def Blocks (lo hi width total : ℝ) (good : ℕ → Prop) : Prop :=
  ∃ family : Finset (Finset ℕ),
    (∀ block ∈ family, ∃ a b : ℕ, a ≤ b ∧ block = Finset.Icc a b ∧
      lo ≤ a ∧ (b : ℝ) ≤ hi ∧ width ≤ block.card ∧ ∀ j ∈ block, good j) ∧
    (∀ s ∈ family, ∀ t ∈ family, s ≠ t → Disjoint s t) ∧
    total ≤ (family.biUnion id).card

def eta (U : Set (Euc d)) (N : ℝ) : ℝ :=
  loss U (((d : ℝ) + 2) / (12 * predict U (16 * N))) / (64 * vol U)

def Gain (U : Set (Euc d)) (η : ℝ) (j : ℕ) : Prop :=
  predict U (j * (1 + η)) < dirichletEig U j ∧
  ∀ E ∈ Set.Icc (predict U j) (predict U (j * (1 + η))), ∀ σ : ℝ, 0 ≤ σ →
    0 < freq U 1 (Real.sqrt E) / 17 ∧
    freq U 1 (Real.sqrt E) / 17 ≤ freq U σ (Real.sqrt E) ∧
    riesz U σ E < discrete U σ E

end Drum
end

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

variable {d : ℕ}

def variation (U : Set (Euc d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : Euc d → Euc d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in U, ∑ i : Fin d, pd i (fun y => φ.val y i) x)

/-- Inhomogeneous capacity at length h on the smooth core. -/
def cap (h : ℝ) (K : Set (Euc d)) : ℝ :=
  sInf {c : ℝ | ∃ v ∈ testFunctions (Set.univ : Set (Euc d)),
    (∃ O : Set (Euc d), IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, 1 ≤ v x) ∧
    c = mass v + h ^ 2 * energy v}

def gaussianAverage (U : Set (Euc d)) (h : ℝ) (x : Euc d) : ℝ :=
  (∫ y in U, Real.exp (-(‖x - y‖ ^ 2) / (2 * h ^ 2))) /
    ((Real.sqrt (2 * Real.pi) * h) ^ d)

def cracks (U : Set (Euc d)) (h τ : ℝ) : Set (Euc d) :=
  Uᶜ ∩ {x | 1 / 2 + τ ≤ gaussianAverage U h x}

def crackCost (U : Set (Euc d)) (h τ : ℝ) : ℝ :=
  cap h (cracks U h τ)

def translation (U : Set (Euc d)) (r : ℝ) : ℝ :=
  let ball := Metric.ball (0 : Euc d) 1
  (∫ z in ball, shiftGap U (r • z)) /
    (r * (∫ z in ball, |if hd : 0 < d then z ⟨0, hd⟩ else 0|))

def sizeAtOne (U : Set (Euc d)) : ℝ := translation U 1

def Flat (U : ℕ → Set (Euc d)) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun i => translation (U i) r / sizeAtOne (U i)) atTop (𝓝 1)

def surfaceCoeff (d : ℕ) (σ : ℝ) : ℝ :=
  weylConst σ (d - 1) / (4 * weylConst σ d)

/-- An extended-real lower limit bound, including the possibility of positive infinity. -/
def Lower {ι : Type*} (l : Filter ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℝ, a < c → ∀ᶠ i in l, a ≤ f i

def FixedCracks (U : Set (Euc d)) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    Tendsto (fun h => crackCost U h τ / h) (𝓝[>] 0) (𝓝 0)

def SmallCracks (U : ℕ → Set (Euc d)) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    Tendsto (fun i => crackCost (U i) 1 τ / sizeAtOne (U i)) atTop (𝓝 0)

inductive Heat where
  | trace | content | resolvent

def Heat.value (q : Heat) (U : Set (Euc d)) (t : ℝ) : ℝ :=
  match q with
  | .trace => traceLoss U t
  | .content => contentLoss U t
  | .resolvent => loss U t

def Heat.coeff (q : Heat) (t : ℝ) : ℝ :=
  match q with
  | .trace => Real.sqrt (Real.pi * t) / 2
  | .content => 2 * Real.sqrt t / Real.sqrt Real.pi
  | .resolvent => Real.sqrt t

def normHeat (U : ℕ → Set (Euc d)) (q : Heat) (t : ℝ) (i : ℕ) : ℝ :=
  q.value (U i) t / (q.coeff t * sizeAtOne (U i))

def normSpectral (U : ℕ → Set (Euc d)) (σ E : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt E * deficit (U i) σ E / sizeAtOne (U i)

/-- A common lower coefficient c for the excess in all four estimates. MovingBoundary requires c > 0.
The error, in units of M, can be made arbitrarily small. -/
def Quantitative (U : ℕ → Set (Euc d)) (t E σ τ c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    let m := sizeAtOne (U i)
    let lower := c * crackCost (U i) 1 τ - ε * m
    (∀ q : Heat, lower ≤ q.value (U i) t - q.coeff t * m) ∧
    lower ≤ deficit (U i) σ E - surfaceCoeff d σ * m / Real.sqrt E

def MovingLimits (U : ℕ → Set (Euc d)) : Prop :=
  (∀ q : Heat, ∀ t : ℝ, 0 < t → Lower atTop (normHeat U q t) 1) ∧
  (∀ σ E : ℝ, 0 < σ → 0 < E → Lower atTop (normSpectral U σ E) (surfaceCoeff d σ)) ∧
  (∀ q : Heat, ∀ t : ℝ, 0 < t →
    (Tendsto (normHeat U q t) atTop (𝓝 1) ↔ SmallCracks U)) ∧
  (∀ σ E : ℝ, 0 < σ → 0 < E →
    (Tendsto (normSpectral U σ E) atTop (𝓝 (surfaceCoeff d σ)) ↔ SmallCracks U))

def SharpAt {ι : Type*} (l : Filter ι) (f : ι → ℝ) (c : ℝ) (Q : Prop) : Prop :=
  Lower l f c ∧ (Tendsto f l (𝓝 c) ↔ Q)

def FixedLimits (U : Set (Euc d)) : Prop :=
  let P := (variation U).toReal
  (∀ q : Heat, SharpAt (𝓝[>] 0) (fun h => q.value U (h ^ 2) / h)
    (q.coeff 1 * P) (FixedCracks U)) ∧
  ∀ σ : ℝ, 0 < σ → SharpAt (𝓝[>] 0) (fun h => deficit U σ (h ^ 2)⁻¹ / h)
    (surfaceCoeff d σ * P) (FixedCracks U)

def TruncatedHalfSpace (S K : Set (Euc d)) (L δ : ℝ) : Prop :=
  ∀ x ∈ K, ∃ n : Euc d, ‖n‖ = 1 ∧
    Metric.ball x L ∩ {y | -δ < ⟪y - x, n⟫} ⊆ S

def obstacleCost (S U : Set (Euc d)) (σ : ℝ) : ℝ := riesz S σ 1 - riesz U σ 1

def baseRank (U : Set (Euc d)) : ℝ := weylConst 0 d * vol U

def correctionRatio (U : Set (Euc d)) (x : ℝ) : ℝ :=
  surfaceCoeff d 0 * sizeAtOne U / (vol U * Real.sqrt (predict U x))

def boundaryShift (U : Set (Euc d)) (P x : ℝ) : ℝ :=
  weylConst 0 (d - 1) * P * predict U x ^ (((d : ℝ) - 1) / 2) / 4

def LocalGain (U : Set (Euc d)) (ε : ℝ) (j : ℕ) : Prop :=
  let b := predict U (j * (1 + (1 - ε) * correctionRatio U j))
  (j : ℝ) * correctionRatio U j = boundaryShift U (sizeAtOne U) j ∧
  b < dirichletEig U j ∧ ∀ E ∈ Set.Icc (predict U j) b, ∀ σ : ℝ, 0 ≤ σ →
    riesz U σ E < discrete U σ E ∧
    (σ ≤ 1 → ε / 8 * surfaceCoeff d σ * sizeAtOne U * E ^ (-(1 : ℝ) / 2) ≤ deficit U σ E)

def LocalBlocks (U : Set (Euc d)) (b ε : ℝ) : Prop :=
  let N := baseRank U
  Blocks N (b * N) (ε * N * correctionRatio U (b * N) / 16)
    (ε * (b - 1) * N / 4096) (LocalGain U ε)

def Ranks (U : Set (Euc d)) (b ε N : ℝ) : Prop :=
  ∃ s : Finset ℕ, ε * (b - 1) * N / 8192 ≤ s.card ∧
    ∀ j ∈ s, N ≤ j ∧ (j : ℝ) ≤ b * N ∧
      predict U (j + (1 - ε) * boundaryShift U (variation U).toReal j) < dirichletEig U j

end Drum
end

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- For a real symmetric matrix the sum of the negative parts of the eigenvalues.
The supremum formulation allows an arbitrary orthogonal change of basis. -/
def negativeTrace {m : ℕ} (C : Mat m) : ℝ :=
  sSup {r | ∃ Q : Mat m, Q.transpose * Q = 1 ∧
    r = ∑ i, max (-(Q.transpose * C * Q) i i) 0}

/-- The free-end quadratic form on continuously differentiable paths, with no endpoint constraint. -/
def freeForm {m : ℕ} (b : ℝ) (L : ℝ → Mat m) (u : ℝ → Euc m) : ℝ :=
  ∫ t in (0 : ℝ)..b, ‖deriv u t‖ ^ 2 - ∑ i, ∑ j, u t i * L t i j * u t j

/-- A finite family whose every nonzero linear combination has strictly negative form.
Continuously differentiable paths restricted to the interval are a form core for free endpoints. -/
def NegativeSpace {m : ℕ} (b : ℝ) (L : ℝ → Mat m) (n : ℕ) : Prop :=
  ∃ u : Fin n → ℝ → Euc m, (∀ i, ContDiff ℝ 1 (u i)) ∧
    ∀ a : Fin n → ℝ, a ≠ 0 → freeForm b L (∑ i, a i • u i) < 0

/-- Write F = R², where R is any positive definite real symmetric matrix. -/
def phaseBound {m : ℕ} (R : Mat m) (L : ℝ → Mat m) (t : ℝ) : ℝ :=
  Matrix.trace (R * R) - negativeTrace (R⁻¹ * (L t - (R * R) * (R * R)) * R⁻¹)

end Drum
end

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

/-- Lemma 3.1. For a ≥ 1 and δ ≥ 0, the reciprocal of the multiplier minus one is at least (a +
2)δ²/12, with optimal coefficient for each a. -/
def SharpMultiplier : Prop :=
  ∀ a : ℝ, 1 ≤ a →
  (∀ δ : ℝ, 0 ≤ δ → (a + 2) / 12 * δ ^ 2 ≤ (multiplier a δ)⁻¹ - 1) ∧
  (∀ c : ℝ, (∀ δ : ℝ, 0 ≤ δ → c * δ ^ 2 ≤ (multiplier a δ)⁻¹ - 1) → c ≤ (a + 2) / 12)

/-- Theorem 3.2. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and σ
≥ 1, the normalized deficit lies between the variational loss at the comparison time s = (d +
2σ)/(12 k²) and seven times that loss. At any r > 0, it is at most (1 + 6s/r) times the loss at
r. -/
def HeatComparison : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 1 ≤ σ →
    loss U (timeScale d σ k) ≤ freq U σ k ∧
    (∀ r : ℝ, 0 < r → freq U σ k ≤ (1 + 6 * timeScale d σ k / r) * loss U r) ∧
    freq U σ k ≤ 7 * loss U (timeScale d σ k)

/-- Corollary 3.3. Let U be open with positive finite volume in dimension d ≥ 1. For t > 0 the
normalized trace loss lies between the loss at t/6 and seven times that quantity. -/
def HeatTraceComparison : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {t : ℝ}, 0 < t →
      loss U (t / 6) ≤ traceLoss U t ∧ traceLoss U t ≤ 7 * loss U (t / 6)

/-- Lemma 4.1. For d ≥ 2, open U of finite volume (possibly empty), unit vector e and E > 0,
the transverse translation estimate bounds the closed-count gap from below with a constant
depending only on d. -/
def TranslationBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ (U : Set (Euc d)), IsOpen U → volume U < ⊤ →
      ∀ e : Euc d, ‖e‖ = 1 → ∀ E : ℝ, 0 < E →
      -c * E ^ ((d : ℝ) / 2) * transverseGap U e E ≤ countGap U E

/-- Lemma 5.1. For d ≥ 2, open U of positive finite volume and 0 < E ≤ 1, the signed count gap
satisfies the lower estimate with a dimension-dependent constant strictly below 58. -/
def CountError : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → countConstant d < 58 ∧
    ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∀ {E : ℝ}, 0 < E → E ≤ 1 →
    -countConstant d * weylConst 0 d * E ^ (((d : ℝ) - 1) / 2) * freq U 1 1 ≤ countGap U E

/-- Theorem 6.1. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and
19/20 ≤ σ ≤ 1, the normalized deficit is at least one hundredth of the positive first-order
deficit. -/
def BelowOne : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 19 / 20 ≤ σ → σ ≤ 1 →
      0 < loss U (timeScale d 1 k) / 100 ∧
      loss U (timeScale d 1 k) / 100 ≤ freq U 1 k / 100 ∧ freq U 1 k / 100 ≤ freq U σ k

/-- Theorem 1.1. Let U be open with positive finite volume in dimension d ≥ 1. For every
positive frequency and real order at least 19/20, the Riesz mean is strictly below the
semiclassical volume term. -/
def StrictBound : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 19 / 20 ≤ σ →
      rieszMean σ U (k ^ 2) < weylConst σ d * vol U * k ^ ((d : ℝ) + 2 * σ)

/-- Theorem 7.1. Let U be open with positive finite volume in dimension d ≥ 2. For k > 0 and σ
≥ 19/20, the discrete comparison holds at energy k². It is strict when k² exceeds the first
predicted energy. -/
def DiscreteComparison : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 19 / 20 ≤ σ →
      riesz U σ (k ^ 2) ≤ discrete U σ (k ^ 2) ∧
      (predict U 1 < k ^ 2 → riesz U σ (k ^ 2) < discrete U σ (k ^ 2))

/-- Lemma 8.2. For b > 0, a real symmetric positive definite matrix R, and a continuous real
symmetric matrix potential on [0,b], a subspace of continuously differentiable paths witnesses
the trace lower bound on the strict negative index with free endpoints. -/
def FreeEnds : Prop :=
  ∀ {m : ℕ} (R : Mat m), R.PosDef → ∀ (L : ℝ → Mat m) (b : ℝ), 0 < b →
    ContinuousOn L (Set.Icc 0 b) → (∀ t ∈ Set.Icc 0 b, (L t).IsHermitian) →
    ∃ n : ℕ, NegativeSpace b L n ∧ (∫ t in (0 : ℝ)..b, phaseBound R L t) ≤ Real.pi * n

/-- Theorem 8.1. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 the
strict count at energy k² satisfies the lower bound with factor 32 multiplying the loss at the
first-order comparison time. -/
def StrictCountBound : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∀ {k : ℝ}, 0 < k →
    weylConst 0 d * vol U * k ^ d - strictCount U (k ^ 2) ≤
      32 * weylConst 0 d * k ^ d * loss U (timeScale d 1 k)

/-- Corollary 8.3. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and
σ ≥ 0 the signed normalized deficit is at least −616 times and at most 32 times the variational
loss at the comparison time. Order zero uses the inclusive count. -/
def SignedBound : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {k σ : ℝ}, 0 < k → 0 ≤ σ →
    -616 * loss U (timeScale d σ k) ≤ freq U σ k ∧ freq U σ k ≤ 32 * loss U (timeScale d σ k)

/-- Theorem 9.1. Let U be open with positive finite volume in dimension d ≥ 2. For real N ≥
2²⁴, disjoint blocks of consecutive ranks in [N,16N] contain at least N/3200 ranks in total.
Let η be the variational loss at time (d + 2)/(12 P(16N)) divided by 64 times the volume of U,
where P is the predicted energy. Then η ≥ N^(−1/d)/640 and each block contains at least Nη/2
ranks. At every rank j in these blocks the eigenvalue exceeds the prediction at j(1+η).
Throughout the closed interval between the predictions at j and j(1+η), every nonnegative order
has strict discrete comparison and a normalized deficit at least 1/17 of the positive
first-order deficit. -/
def RankBlocks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    ∀ {N : ℝ}, 2 ^ 24 ≤ N → N ^ (-(1 : ℝ) / d) / 640 ≤ eta U N ∧
      Blocks N (16 * N) (N * eta U N / 2) (N / 3200) (Gain U (eta U N))

/-- Proposition A5.1. For d ≥ 2 and δ > 0 there exist L > 1 and c > 0 such that the lower bound
holds at all σ > 0 for every open S of positive finite volume, open U ⊆ S and compact K ⊆ S ∖ U
satisfying TruncatedHalfSpace S K L δ. For all such S the upper bounds on removing any compact
K ⊆ S hold for 0 < σ < 1 and for σ ≥ 1, with a constant depending only on d and no half-space
restriction. -/
def Obstacle : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ δ : ℝ, 0 < δ → ∃ L c : ℝ, 1 < L ∧ 0 < c ∧
      ∀ S U K : Set (Euc d), IsFiniteVolOpen S → IsOpen U → U ⊆ S →
      IsCompact K → K ⊆ S \ U → TruncatedHalfSpace S K L δ →
      ∀ σ : ℝ, 0 < σ →
        c * σ * (2 : ℝ) ^ (-max (σ - 1) 0) * cap 1 K ≤ obstacleCost S U σ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ S K : Set (Euc d), IsFiniteVolOpen S → IsCompact K → K ⊆ S →
      ∀ σ : ℝ, 0 < σ →
      (1 ≤ σ → obstacleCost S (S \ K) σ ≤ C * cap 1 K) ∧
      (σ < 1 → obstacleCost S (S \ K) σ ≤ C * cap 1 K ^ σ * (loss S 1 + cap 1 K) ^ (1 - σ)))

/-- Theorem A1.2. Let d ≥ 2 and let the open sets have positive finite volume and Tᵢ(r)/Tᵢ(1) →
1 at every r > 0. For the three heat losses at any fixed positive time and the spectral deficit
at any fixed positive energy and positive order, the lower limit as i → ∞ of each normalized
quantity is at least its stated coefficient. Convergence to that coefficient at any one such
choice is equivalent to the crack condition holding for every 0 < τ < 1/2. For fixed t, E, σ >
0 and 0 < τ < 1/2, a single c > 0 depends only on these parameters and d. For each ε > 0 and
all sufficiently large i, each unnormalized excess is at least c times the crack cost minus
εTᵢ(1). The starting index may depend on ε and the sequence. Assumes the motion and bridge laws
at all positive times in each dimension at least two. -/
def MovingBoundary : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) → Flat U → MovingLimits U) ∧
    (∀ t E σ τ : ℝ, 0 < t → 0 < E → 0 < σ → 0 < τ → τ < 1 / 2 →
      ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ → Set (Euc d), (∀ i, IsFiniteVolOpen (U i)) →
        Flat U → Quantitative U t E σ τ c)

/-- Theorem A1.1. For d ≥ 2 and a fixed open set of positive finite volume and finite
perimeter, take h ↓ 0. The lower limits of the three heat losses at h² divided by h, and of the
spectral deficit at h⁻² divided by h for every positive order, are at least the stated
multiples of the perimeter. For each such quantity, convergence to its bound is equivalent to
the capacity condition holding for every 0 < τ < 1/2. Assumes the motion and bridge laws at all
positive times in each dimension at least two. -/
def FixedBoundary : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U →
    variation U < ⊤ → FixedLimits U

/-- Theorem A7.1. For d ≥ 2, open sets of positive finite volume with Tᵢ(r)/Tᵢ(1) → 1 at every
r > 0, b > 1 and 0 < ε < 1/2, put Nᵢ equal to the order-zero Weyl constant times the volume of
Uᵢ. For all large i the interval [Nᵢ,bNᵢ] contains disjoint blocks of consecutive ranks, at
least ε(b − 1)Nᵢ/4096 ranks in total and at least εNᵢqᵢ(bNᵢ)/16 per block. Here qᵢ is the
relative boundary correction defined by correctionRatio. The eigenvalue at each such rank j
exceeds the prediction at j(1 + (1 − ε)qᵢ(j)). Between the original and shifted predictions,
endpoints included, the strict discrete comparison holds for every nonnegative order, with the
ε/8 lower bound for orders from zero through one. Assumes the bridge law at all positive times
in each dimension at least two. -/
def MovingRanks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : ℕ → Set (Euc d)}, (∀ i, IsFiniteVolOpen (U i)) → Flat U →
    ∀ {b ε : ℝ}, 1 < b → 0 < ε → ε < 1 / 2 → ∀ᶠ i in atTop, LocalBlocks (U i) b ε

/-- Corollary A7.2. For d ≥ 2 and a fixed open set of positive finite volume and finite
perimeter, b > 1 and 0 < ε < 1/2, at least ε(b − 1)N/8192 ranks in [N,bN] eventually satisfy
the strict inequality with the rank shifted by (1 − ε) times the perimeter correction for real
N tending to infinity. Assumes the bridge law at all positive times in each dimension at least
two. -/
def FixedRanks : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → variation U < ⊤ →
    ∀ {b ε : ℝ}, 1 < b → 0 < ε → ε < 1 / 2 → ∀ᶠ N : ℝ in atTop, Ranks U b ε N

end Drum
end

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
namespace Drum
open Classical

namespace Moving
variable {d : ℕ}

abbrev Path (d : ℕ) := ℕ → Euc d

def points (p : Path d) : Option ℕ → Set (Euc d)
  | none => closure (Set.range p)
  | some n => Set.range (fun j : Fin (n+1) => p j)

def width (Z : Set (Euc d)) (n : Euc d) : ℝ := sSup (insert 0 ((fun z => -⟪z,n⟫) '' Z))

def radius (Z : Set (Euc d)) : ℝ := sSup (insert 0 ((fun z => ‖z‖) '' Z))

def FullRange (Z : Set (Euc d)) : Prop := IsCompact Z ∧ IsConnected Z ∧ 0 ∈ Z

def maxLaw (a c : ℝ) : Measure ℝ :=
  Measure.map (fun u : ℝ => c * Real.sqrt u)
    ((volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u => ENNReal.ofReal (Real.exp (-u) * u^(a-1) / Real.Gamma a)))

def projectionMeasure (q : Heat) (t : ℝ) : Measure ℝ :=
  match q with
  | .trace => maxLaw 1 (Real.sqrt t)
  | .content => maxLaw (1/2) (2*Real.sqrt t)
  | .resolvent => 0

structure ReflectionData (d : ℕ) (q : Heat) (t : ℝ) where
  μ : Measure (Path d)
  prob : IsProbabilityMeasure μ
  paths : ∀ᵐ p ∂μ, FullRange (points p none) ∧ p 0 = 0
  isotropic : ∀ i : ℕ, ∀ n m : Euc d, ‖n‖ = 1 → ‖m‖ = 1 →
    (∫ p, width (points p (some i)) n ∂μ) = ∫ p, width (points p (some i)) m ∂μ
  reflection : ∀ n : Euc d, ‖n‖ = 1 →
    Measure.map (fun p => width (points p none) n) μ = projectionMeasure q t

/-- A real orthonormal basis for the Dirichlet form. Its energy expansion
holds on smooth compactly supported tests. Each mode is itself recovered
from such tests in L² with energies tending to the stated eigenvalue. -/
def FormBasis (U : Set (Euc d)) (v : ℕ → Euc d → ℝ) : Prop :=
  (∀ j, MemLp (v j) 2 ∧ (∀ x ∉ U, v j x = 0) ∧ ContDiffOn ℝ ∞ (v j) U) ∧
  (∀ i j, l2Inner (v i) (v j) = if i = j then 1 else 0) ∧
  (∀ f : Euc d → ℝ, MemLp f 2 → (∀ x ∉ U, f x = 0) →
    HasSum (fun j => l2Inner (v j) f ^ 2) (mass f)) ∧
  (∀ f ∈ testFunctions U,
    HasSum (fun j => dirichletEig0 U j * l2Inner (v j) f ^ 2) (energy f)) ∧
  ∀ j, ∃ f : ℕ → Euc d → ℝ, (∀ n, f n ∈ testFunctions U) ∧
    Tendsto (fun n => mass (f n - v j)) atTop (𝓝 0) ∧
    Tendsto (fun n => energy (f n)) atTop (𝓝 (dirichletEig0 U j))

/-- The Dirichlet heat kernel extended by zero. Its rows are specified
in the spectral basis. Pointwise composition fixes even the diagonal. -/
def SpectralKernel (U : Set (Euc d)) (K : ℝ → Euc d → Euc d → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → ∀ x, MemLp (K t x) 2 ∧ ∀ y ∉ U, K t x y = 0) ∧
  (∀ t : ℝ, 0 < t → ∀ x y, K t x y = K t y x) ∧
  (∀ s t : ℝ, 0 < s → 0 < t → ∀ x z, K (s+t) x z = ∫ y, K s x y * K t y z) ∧
  ∃ v, FormBasis U v ∧ ∀ t : ℝ, 0 < t → ∀ j x,
    l2Inner (v j) (K t x) = Real.exp (-t * dirichletEig0 U j) * v j x

/-- At an interior starting point, survival for motion is the mass of
the killed transition density. For a returning bridge it is the killed
diagonal divided by the free diagonal. Only finite unions are tested. -/
def PointSurvival (μ : Measure (Path d)) (q : Heat) (t : ℝ) : Prop :=
  ∀ (c : ℕ → Euc d) (r : ℕ → ℝ), (∀ i, 0 < r i) → ∀ n : ℕ,
    let U := ⋃ i ≤ n, Metric.ball (c i) (r i)
    ∀ K, SpectralKernel U K → ∀ x ∈ U,
      μ.real {p | ∀ z ∈ points p none, x + z ∈ U} =
        match q with
        | .content => ∫ y, K t x y
        | .trace => (4 * Real.pi * t) ^ ((d : ℝ) / 2) * K t x x
        | .resolvent => 0

/-- For every t > 0 there is a probability on sequences of displacements.
Almost surely the initial sample is zero and the range closure is compact,
connected and contains zero. The law specifies isotropy of expected finite
sample widths, the one-dimensional maximum distribution and pointwise
survival on nonempty finite unions of open balls of positive radii. -/
def PointLaw (d : ℕ) (q : Heat) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ P : ReflectionData d q t, PointSurvival P.μ q t

end Moving

namespace Paper

/-- Lemma 3.1. For a ≥ 1 and δ ≥ 0, the reciprocal of the multiplier minus one is at least (a +
2)δ²/12, with optimal coefficient for each a. -/
theorem lemma_3_1 : SharpMultiplier := by sorry

/-- Theorem 3.2. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and σ
≥ 1, the normalized deficit lies between the variational loss at the comparison time s = (d +
2σ)/(12 k²) and seven times that loss. At any r > 0, it is at most (1 + 6s/r) times the loss at
r. -/
theorem theorem_3_2 : HeatComparison := by sorry

/-- Corollary 3.3. Let U be open with positive finite volume in dimension d ≥ 1. For t > 0 the
normalized trace loss lies between the loss at t/6 and seven times that quantity. -/
theorem corollary_3_3 : HeatTraceComparison := by sorry

/-- Lemma 4.1. For d ≥ 2, open U of finite volume (possibly empty), unit vector e and E > 0,
the transverse translation estimate bounds the closed-count gap from below with a constant
depending only on d. -/
theorem lemma_4_1 : TranslationBound := by sorry

/-- Lemma 5.1. For d ≥ 2, open U of positive finite volume and 0 < E ≤ 1, the signed count gap
satisfies the lower estimate with a dimension-dependent constant strictly below 58. -/
theorem lemma_5_1 : CountError := by sorry

/-- Theorem 6.1. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and
19/20 ≤ σ ≤ 1, the normalized deficit is at least one hundredth of the positive first-order
deficit. -/
theorem theorem_6_1 : BelowOne := by sorry

/-- Theorem 1.1. Let U be open with positive finite volume in dimension d ≥ 1. For every
positive frequency and real order at least 19/20, the Riesz mean is strictly below the
semiclassical volume term. -/
theorem theorem_1_1 : StrictBound := by sorry

/-- Theorem 7.1. Let U be open with positive finite volume in dimension d ≥ 2. For k > 0 and σ
≥ 19/20, the discrete comparison holds at energy k². It is strict when k² exceeds the first
predicted energy. -/
theorem theorem_7_1 : DiscreteComparison := by sorry

/-- Lemma 8.2. For b > 0, a real symmetric positive definite matrix R, and a continuous real
symmetric matrix potential on [0,b], a subspace of continuously differentiable paths witnesses
the trace lower bound on the strict negative index with free endpoints. -/
theorem lemma_8_2 : FreeEnds := by sorry

/-- Theorem 8.1. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 the
strict count at energy k² satisfies the lower bound with factor 32 multiplying the loss at the
first-order comparison time. -/
theorem theorem_8_1 : StrictCountBound := by sorry

/-- Corollary 8.3. Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and
σ ≥ 0 the signed normalized deficit is at least −616 times and at most 32 times the variational
loss at the comparison time. Order zero uses the inclusive count. -/
theorem corollary_8_3 : SignedBound := by sorry

/-- Theorem 9.1. Let U be open with positive finite volume in dimension d ≥ 2. For real N ≥
2²⁴, disjoint blocks of consecutive ranks in [N,16N] contain at least N/3200 ranks in total.
Let η be the variational loss at time (d + 2)/(12 P(16N)) divided by 64 times the volume of U,
where P is the predicted energy. Then η ≥ N^(−1/d)/640 and each block contains at least Nη/2
ranks. At every rank j in these blocks the eigenvalue exceeds the prediction at j(1+η).
Throughout the closed interval between the predictions at j and j(1+η), every nonnegative order
has strict discrete comparison and a normalized deficit at least 1/17 of the positive
first-order deficit. -/
theorem theorem_9_1 : RankBlocks := by sorry

/-- Proposition A5.1. For d ≥ 2 and δ > 0 there exist L > 1 and c > 0 such that the lower bound
holds at all σ > 0 for every open S of positive finite volume, open U ⊆ S and compact K ⊆ S ∖ U
satisfying TruncatedHalfSpace S K L δ. For all such S the upper bounds on removing any compact
K ⊆ S hold for 0 < σ < 1 and for σ ≥ 1, with a constant depending only on d and no half-space
restriction. -/
theorem proposition_A5_1 : Obstacle := by sorry

/-- Theorem A1.2. Let d ≥ 2 and let the open sets have positive finite volume and Tᵢ(r)/Tᵢ(1) →
1 at every r > 0. For the three heat losses at any fixed positive time and the spectral deficit
at any fixed positive energy and positive order, the lower limit as i → ∞ of each normalized
quantity is at least its stated coefficient. Convergence to that coefficient at any one such
choice is equivalent to the crack condition holding for every 0 < τ < 1/2. For fixed t, E, σ >
0 and 0 < τ < 1/2, a single c > 0 depends only on these parameters and d. For each ε > 0 and
all sufficiently large i, each unnormalized excess is at least c times the crack cost minus
εTᵢ(1). The starting index may depend on ε and the sequence. Assumes the motion and bridge laws
at all positive times in each dimension at least two. -/
theorem theorem_A1_2
    (motion : ∀ d, 2 ≤ d → Moving.PointLaw d .content)
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : MovingBoundary := by sorry

/-- Theorem A1.1. For d ≥ 2 and a fixed open set of positive finite volume and finite
perimeter, take h ↓ 0. The lower limits of the three heat losses at h² divided by h, and of the
spectral deficit at h⁻² divided by h for every positive order, are at least the stated
multiples of the perimeter. For each such quantity, convergence to its bound is equivalent to
the capacity condition holding for every 0 < τ < 1/2. Assumes the motion and bridge laws at all
positive times in each dimension at least two. -/
theorem theorem_A1_1
    (motion : ∀ d, 2 ≤ d → Moving.PointLaw d .content)
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : FixedBoundary := by sorry

/-- Theorem A7.1. For d ≥ 2, open sets of positive finite volume with Tᵢ(r)/Tᵢ(1) → 1 at every
r > 0, b > 1 and 0 < ε < 1/2, put Nᵢ equal to the order-zero Weyl constant times the volume of
Uᵢ. For all large i the interval [Nᵢ,bNᵢ] contains disjoint blocks of consecutive ranks, at
least ε(b − 1)Nᵢ/4096 ranks in total and at least εNᵢqᵢ(bNᵢ)/16 per block. Here qᵢ is the
relative boundary correction defined by correctionRatio. The eigenvalue at each such rank j
exceeds the prediction at j(1 + (1 − ε)qᵢ(j)). Between the original and shifted predictions,
endpoints included, the strict discrete comparison holds for every nonnegative order, with the
ε/8 lower bound for orders from zero through one. Assumes the bridge law at all positive times
in each dimension at least two. -/
theorem theorem_A7_1
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : MovingRanks := by sorry

/-- Corollary A7.2. For d ≥ 2 and a fixed open set of positive finite volume and finite
perimeter, b > 1 and 0 < ε < 1/2, at least ε(b − 1)N/8192 ranks in [N,bN] eventually satisfy
the strict inequality with the rank shifted by (1 − ε) times the perimeter correction for real
N tending to infinity. Assumes the bridge law at all positive times in each dimension at least
two. -/
theorem corollary_A7_2
    (bridge : ∀ d, 2 ≤ d → Moving.PointLaw d .trace) : FixedRanks := by sorry

end Paper

end Drum
end
