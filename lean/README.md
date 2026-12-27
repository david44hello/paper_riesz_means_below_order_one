<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Thirteen numbered results are proved without extra hypotheses. Four are proved given the cited results on Brownian motion and bridges. No custom Lean axioms are used.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean’s kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_riesz_means_below_order_one/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# A Positive Fraction of Every Drum's Modes Obeys Pólya's (1954) Conjecture, and So Do All Riesz Means from Order 19/20

Dave Goel

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_riesz_means_below_order_one).

For the Dirichlet Laplacian on open sets of positive finite volume in dimension at least one, the Riesz mean lies strictly below its semiclassical bound at every positive energy and every real order from 19/20 onward. In dimensions at least two, every interval of ranks [N,16N] with N ≥ 2²⁴ contains at least N/3200 ranks with a strict improvement over the Pólya prediction. The proof makes no assertion of the individual Pólya inequality at every rank.

All 17 numbered results of version 2 are included. Thirteen have no extra proof hypotheses. Theorems A1.1 and A1.2 use two probability laws, for Brownian motion and its bridge. The pointwise survival formula in each law is required only on nonempty finite unions of open balls. Theorem A7.1 and Corollary A7.2 use the bridge law alone. No custom axioms are declared. The audit lists the kernel dependencies for every numbered result.

The registry comparison covers 13 results, nine without extra hypotheses and four with the specified probability inputs. Lemmas 3.1, 4.1, 5.1 and 8.2 are supporting results. All four are proved without extra hypotheses in the library and are outside the registry comparison.

## What the proofs cover

Unless indicated otherwise, the drum is an open subset of Euclidean space of positive finite volume. The statements below follow the proof order. Write V for volume, L(σ,d) for the semiclassical constant and R(σ,E) for the Riesz sum, with the inclusive count at order zero. At energy E = k² > 0 the deficit in volume units is V − R(σ,E)/(L(σ,d) E^(d/2 + σ)). For t > 0 the trace loss is V − (4πt)^(d/2) × heatTrace(t). The variational loss is the infimum over smooth compactly supported tests v in the drum of the integral of (1 − v)² plus the time parameter times the Dirichlet energy of v. The comparison time is (d + 2σ)/(12 k²).

For flat families, Tᵢ(r) integrates the volume of the symmetric difference of Uᵢ and its translate by rz over z in the unit ball, then divides by r times the integral of the absolute first coordinate over that ball. Put Mᵢ = Tᵢ(1). Divide the resolvent, heat content and trace losses by Mᵢ times √t, 2√t/√π and √(πt)/2 respectively. Each lower limit is at least one. The spectral deficit times √E divided by Mᵢ has lower limit at least aσ = L(σ,d − 1)/(4 L(σ,d)). These statements use the hypotheses of Theorem A1.2, including fixed positive time, energy and spectral order. For a fixed drum in Theorem A1.1 the three lower coefficients at unit time and the spectral coefficient aσ multiply the perimeter.

See the [precise definitions and hypotheses](RegistryChallenge.lean) and [the assembled proofs](Drum/Paper/Statements.lean).

| Result | Conclusion | Extra inputs |
| --- | --- | --- |
| Lemma 3.1 | For a ≥ 1 and δ ≥ 0, the reciprocal of the multiplier minus one is at least (a + 2)δ²/12, with optimal coefficient for each a. The multiplier is one minus the chord value at δ²/4 for a = 1. For a > 1 use one minus the mean chord value at δ²/(4w) for a beta variable w with parameters 5/2 and (a − 1)/2. | None |
| Theorem 3.2 | Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and σ ≥ 1, the normalized deficit lies between the variational loss at the comparison time s = (d + 2σ)/(12 k²) and seven times that loss. At any r > 0, it is at most (1 + 6s/r) times the loss at r. | None |
| Corollary 3.3 | Let U be open with positive finite volume in dimension d ≥ 1. For t > 0 the normalized trace loss lies between the loss at t/6 and seven times that quantity. | None |
| Lemma 4.1 | For d ≥ 2, open U of finite volume (possibly empty), unit vector e and E > 0, the Weyl count prediction minus the inclusive count is at least −c(d) E^(d/2) times the supremum of the volumes of symmetric differences under translations perpendicular to e of length at most 1/√E. The constant c(d) is positive. | None |
| Lemma 5.1 | For d ≥ 2, open U of positive finite volume and 0 < E ≤ 1, the Weyl count prediction minus the inclusive count is at least −C(d) L(0,d) E^((d − 1)/2) times the first-order deficit at energy one, with C(d) < 58. | None |
| Theorem 6.1 | Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and 19/20 ≤ σ ≤ 1, the normalized deficit is at least one hundredth of the positive first-order deficit. | None |
| Theorem 1.1 | Let U be open with positive finite volume in dimension d ≥ 1. For every positive frequency and real order at least 19/20, the Riesz mean is strictly below the semiclassical volume term. | None |
| Theorem 7.1 | Let U be open with positive finite volume in dimension d ≥ 2. For k > 0 and σ ≥ 19/20, the discrete comparison holds at energy k². It is strict when k² exceeds the first predicted energy. | None |
| Lemma 8.2 | For b > 0, a real symmetric positive definite matrix F written as R² with R positive definite, and a continuous real symmetric matrix potential on [0,b], a subspace of continuously differentiable paths witnesses the trace lower bound for F on the strict negative index with free endpoints. | None |
| Theorem 8.1 | Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 the strict count at energy k² is at least the order-zero Weyl constant times k^d times (the volume of U minus 32 times the loss at time (d + 2)/(12 k²)). | None |
| Corollary 8.3 | Let U be open with positive finite volume in dimension d ≥ 1. For k > 0 and σ ≥ 0 the signed normalized deficit is at least −616 times and at most 32 times the variational loss at the comparison time. Order zero uses the inclusive count. | None |
| Theorem 9.1 | Let U be open with positive finite volume in dimension d ≥ 2. For real N ≥ 2²⁴, disjoint blocks of consecutive ranks in [N,16N] contain at least N/3200 ranks in total. Let η be the variational loss at time (d + 2)/(12 P(16N)) divided by 64 times the volume of U, where P is the predicted energy. Then η ≥ N^(−1/d)/640 and each block contains at least Nη/2 ranks. At every rank j in these blocks the eigenvalue exceeds the prediction at j(1+η). Throughout the closed interval between the predictions at j and j(1+η), every nonnegative order has strict discrete comparison and a normalized deficit at least 1/17 of the positive first-order deficit. | None |
| Proposition A5.1 | At energy one and capacity length one, for d ≥ 2 and δ > 0 there exist L > 1 and c > 0 such that the lower bound holds at all σ > 0 for every open S of positive finite volume, open U ⊆ S and compact K ⊆ S ∖ U such that, at each x in K, some unit vector n satisfies y ∈ S for every y in the open ball of radius L about x with (y − x)·n > −δ. For all such S the upper bounds on removing any compact K ⊆ S hold for 0 < σ < 1 and for σ ≥ 1, with a constant depending only on d and no half-space restriction. | None |
| Theorem A1.2 | Let d ≥ 2 and let the open sets have positive finite volume and Tᵢ(r)/Tᵢ(1) → 1 at every r > 0. For the three heat losses at any fixed positive time and the spectral deficit at any fixed positive energy and positive order, the lower limit as i → ∞ of each normalized quantity is at least its stated coefficient. Convergence to that coefficient at any one such choice is equivalent to the crack condition holding for every 0 < τ < 1/2. For fixed t, E, σ > 0 and 0 < τ < 1/2, a single c > 0 depends only on these parameters and d. For each ε > 0 and all sufficiently large i, each unnormalized excess is at least c times the crack cost minus εTᵢ(1). The starting index may depend on ε and the sequence. | Motion and bridge laws |
| Theorem A1.1 | For d ≥ 2 and a fixed open set of positive finite volume and finite perimeter, take h ↓ 0. The lower limits of the three heat losses at h² divided by h, and of the spectral deficit at h⁻² divided by h for every positive order, are at least the stated multiples of the perimeter. For each such quantity, convergence to its bound is equivalent to the capacity condition holding for every 0 < τ < 1/2. Thus equality at one positive Riesz order implies equality at every positive order and for all three heat losses. | Motion and bridge laws |
| Theorem A7.1 | For d ≥ 2, open sets of positive finite volume with Tᵢ(r)/Tᵢ(1) → 1 at every r > 0, b > 1 and 0 < ε < 1/2, put Nᵢ equal to the order-zero Weyl constant times the volume of Uᵢ. For all large i the interval [Nᵢ,bNᵢ] contains disjoint blocks of consecutive ranks, at least ε(b − 1)Nᵢ/4096 ranks in total and at least εNᵢqᵢ(bNᵢ)/16 per block. Here qᵢ is the relative boundary correction defined by correctionRatio. The eigenvalue at each such rank j exceeds the prediction at j(1 + (1 − ε)qᵢ(j)). Between the original and shifted predictions, endpoints included, the strict discrete comparison holds for every nonnegative order. For 0 ≤ σ ≤ 1 and energy E in that interval, the normalized deficit is at least ε/8 times the surface coefficient times Tᵢ(1)/√E. | Bridge law |
| Corollary A7.2 | For d ≥ 2 and a fixed open set of positive finite volume and finite perimeter, b > 1 and 0 < ε < 1/2, at least ε(b − 1)N/8192 ranks in [N,bN] eventually satisfy the strict inequality with the rank shifted by (1 − ε) times the perimeter correction for real N tending to infinity. | Bridge law |

## What is assumed

The two explicit typed inputs are `Moving.PointLaw d .content` for motion and `Moving.PointLaw d .trace` for bridges. Each is required for all positive times in dimensions d ≥ 2.

The Brownian generator is Δ, giving variance 2t in each coordinate of the motion. For d ≥ 2 and t > 0, each law requires a probability measure on sequences of displacements. Almost surely the initial sample is zero and the closure of the range is compact, connected and contains zero. The laws give rotation invariance of expected finite-sample widths and the distribution of the maximum in every unit direction. They also specify survival at each interior starting point in a nonempty finite union of open balls of positive radii. The balls may overlap or be disjoint. The paper recalls a derivation of the survival formulas in Section A3. Lean takes their cited pointwise versions as hypotheses. For motion the probability is the mass of the Dirichlet heat kernel row. For a bridge it is the diagonal kernel value multiplied by (4πt)^(d/2). Lean constructs a kernel satisfying the spectral definition, integrates the pointwise identities, derives the radius moments and extends the integrated identities to arbitrary open sets of positive finite volume. The construction of the Brownian processes and their probability laws remains outside Lean.

The [reading guide](WHAT_TO_READ.md) gives the probability references and explains the analytic arguments. Coverage here is for the numbered results. The unnumbered general weak-convergence assertion, the sparse-perforation consequence, the slowly varying extension and the examples of convex sets and a removed disk are outside the scope of this package.

## How to verify

Install Git and [elan](https://github.com/leanprover/elan). In this folder run

```sh
bash scripts/check.sh
```

The toolchain and dependency revisions are pinned. The first run needs network access for Lean and Mathlib. The check verifies the statement hashes, scans the sources, builds the proofs and audits the declarations. A successful run ends with `PASS Build, source scan and mapped declaration audit.` For a separate comparison, put the toolchain executables on the command path and run

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

The challenge is intentionally separate from the solution. The 13 open bodies in the challenge identify the goals that Comparator matches to the library.

## Rights

Copyright (C) Dave Goel 2026–now. The [root license](../LICENSE) applies CC BY-NC-SA 4.0 to the new Lean work and documentation in this distribution. Earlier grants and third-party licenses are preserved. See [third-party notices](THIRD_PARTY.md).
