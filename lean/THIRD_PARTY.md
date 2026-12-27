# Sources, adaptations and rights for the Dirichlet proofs

Version 2 · Lean 4.37.1

The 13 files in `third_party/PaperLib/Geometry/Riemannian/HeatKernel/` come from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Geometry/Riemannian/HeatKernel) at commit `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`. They retain their copyright, contributor notices and references. See [the Apache 2.0 licence](../third_party/LICENSE-PaperLib). This is the import closure of `DomainKernelProperties` within PaperLib. Twelve files are unchanged. `DomainMinimality.lean` extends the supersolution comparison to allow a compact negative region and require the differential inequality only in the open set. It retains the original comparison theorem as a consequence. The modification is marked in the file.

The 1,915 modules under `third_party/TauCeti/` are a source subset of [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) at commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`. They retain their contributor notices. In 35 files only the wording in comments has been revised. Each such file is marked. See [the Apache 2.0 licence](../third_party/LICENSE-TauCeti). Both source subsets originally targeted Lean 4.37.0. Here they build from source on 4.37.1.

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) on its original terms. The manifest records all Mathlib dependency revisions. The Picard iteration estimate in `Drum/Proofs/NeumannOriginODE.lean` follows Yury Kudryashov’s scalar contraction estimate in Mathlib’s `Analysis/ODE/PicardLindelof.lean` (2021, Apache 2.0) with parameter-dependent matrix data.

## Earlier code by Dave Goel

The beta integral in `Layer.lean`, `BetaLaw.lean` and `ProjectionBeta.lean`, the domain estimates in `SmallRanksExhaust.lean` and the numerical estimates in `SmallRanksGamma.lean` and `SmallRanksWatson.lean` draw on Dave Goel’s [PolyaSums](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/235abcba84b8c7b74e35f937a65e626cf8c86654/lean/PolyaSums). These files in `Drum/Proofs/` use the notation and smooth variational core of the present paper. The adapted passages are marked in the files. The [notice](../third_party/PolyaSums/NOTICE) and [Apache License 2.0](../third_party/PolyaSums/LICENSE-APACHE) apply to that material.

## Isoperimetric inequalities

The three files ‘CheegerBasic.lean’, ‘CheegerPrekopaLeindler.lean’ and ‘CheegerBrunnMinkowski.lean’ under ‘Drum/Proofs’ adapt Jonathan Ho’s [Isoperimetric](https://github.com/hojonathanho/isoperimetric) from Lean Pool at revision ‘ede55b0455a05c132cc423ba48e64d36c0958b00’. The adaptations change module names, namespaces and compatibility details for Lean 4.37.1. See the [notice](../third_party/Isoperimetric/NOTICE) and [Apache License 2.0](../third_party/Isoperimetric/LICENSE).

## TauCeti files with revised comments

The following list identifies every file with wording changes. No mathematical declaration in this source subset was changed.

- `third_party/TauCeti/Algebra/Lie/Schur.lean`
- `third_party/TauCeti/AlgebraicTopology/Singular/Additivity.lean`
- `third_party/TauCeti/AlgebraicTopology/Singular/Homotopy/Invariance.lean`
- `third_party/TauCeti/Analysis/Calculus/BumpFunction/DerivativeApproximation.lean`
- `third_party/TauCeti/Analysis/Convex/Gauge/Basic.lean`
- `third_party/TauCeti/Analysis/Matrix/Spectrum.lean`
- `third_party/TauCeti/Analysis/Normed/Operator/Norming.lean`
- `third_party/TauCeti/Analysis/Normed/Operator/RingOpNorm.lean`
- `third_party/TauCeti/Analysis/PDE/Regularity/Classical.lean`
- `third_party/TauCeti/CategoryTheory/Limits/Shapes/Products.lean`
- `third_party/TauCeti/Geometry/Manifold/ExtChartAt.lean`
- `third_party/TauCeti/Geometry/Manifold/LocallyFlat/Basic.lean`
- `third_party/TauCeti/Geometry/Manifold/SmoothEmbedding/Extension/Basic.lean`
- `third_party/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita/Basic.lean`
- `third_party/TauCeti/LinearAlgebra/Dimension/Submodule.lean`
- `third_party/TauCeti/LinearAlgebra/Dual/Lemmas.lean`
- `third_party/TauCeti/MeasureTheory/Function/Lp/Operator/Extension.lean`
- `third_party/TauCeti/MeasureTheory/Group/Measure.lean`
- `third_party/TauCeti/MeasureTheory/Group/OpenSubgroup/Basic.lean`
- `third_party/TauCeti/RingTheory/Huber/RingOfDefinition.lean`
- `third_party/TauCeti/RingTheory/Huber/ZeroSequenceOfUnits.lean`
- `third_party/TauCeti/RingTheory/LocalRing/Basic.lean`
- `third_party/TauCeti/SetTheory/Cardinal/Finite.lean`
- `third_party/TauCeti/Topology/Algebra/InfiniteSum/Constructions.lean`
- `third_party/TauCeti/Topology/Algebra/InfiniteSum/Real.lean`
- `third_party/TauCeti/Topology/Algebra/ProperAction/Basic.lean`
- `third_party/TauCeti/Topology/ContinuousMap/Ascoli.lean`
- `third_party/TauCeti/Topology/JordanCurve/Basic.lean`
- `third_party/TauCeti/Topology/KrullDimension/Basic.lean`
- `third_party/TauCeti/Topology/LimUnder.lean`
- `third_party/TauCeti/Topology/Maps/Proper/Basic.lean`
- `third_party/TauCeti/Topology/MetricSpace/Lebesgue.lean`
- `third_party/TauCeti/Topology/MetricSpace/Thickening.lean`
- `third_party/TauCeti/Topology/OpenPartialHomeomorph/Support.lean`
- `third_party/TauCeti/Topology/Perfect.lean`
