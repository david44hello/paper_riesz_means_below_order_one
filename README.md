# A Positive Fraction of Every Drum's Modes Obeys Pólya's (1954) Conjecture, and So Do All Riesz Means from Order 19/20

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/XFBNG.VBRMG  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25701028  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25660977

## Abstract

Pólya conjectured in 1954 that the number of Dirichlet eigenvalues up to any energy is at most the leading term of Weyl's law. Riesz means sum positive powers of the differences between that energy and the eigenvalues below it. We prove the sharp upper bound with strict inequality for every real order from 19/20 onward, at every positive energy, on every open set of finite positive volume in every dimension. In dimensions at least two we also bound these means by the corresponding sums for the individual Weyl predictions. In each interval from a sufficiently large rank to sixteen times that rank, a positive fraction of these eigenvalues exceed their predictions in long consecutive blocks. Our proof compares the spectral deficit with the amount of heat lost through the boundary. For such sets of finite perimeter in dimensions at least two, we determine when the perimeter gives the exact second term of the heat trace and of the Riesz means. Equality in the limiting boundary correction at a single positive order implies equality at every positive order and for both heat trace and heat content. The criterion measures the capacity of the part of the complement where a Gaussian average of the indicator of the set exceeds one half by any fixed margin between zero and one half. The conjecture for every individual eigenvalue remains open.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_riesz_means_below_order_one/tree/main/lean

Lean 4 (`v4.37.1`) checked all 17 numbered results of version 2 against `lean/RegistryChallenge.lean` via `lake comparator`, and `nanoda 0.4.32` independently verified the exported proofs. Thirteen results are proved unconditionally with no extra hypotheses; four results (Theorems A1.1, A1.2, A7.1, and Corollary A7.2) are proved given cited external results on Brownian motion and Brownian bridge laws passed as explicit theorem parameters (with pointwise survival formulas needed only on nonempty finite unions of open balls); those external Brownian laws are assumed as theorem inputs and are not formalized in Lean. There are no custom axioms (only Lean's standard axioms) and no step specific to this paper is assumed. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md) for exact scope, hypotheses, attributions, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_riesz_means_below_order_one/

## Contents

- `paper/riesz_means_below_order_one_v3.pdf`: the paper (v3, 32 pages).
- `paper/riesz_means_below_order_one_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `third_party/`: notices and license copies for preserved earlier grants and third-party libraries.
- `LICENSE`, `NOTICE`: repository license and attribution notice.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier grants and third-party libraries (`third_party/`, `lean/third_party/`, and marked adapted passages): preserved on their original Apache-2.0 terms; see [`NOTICE`](NOTICE) and [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:10:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981705** (`2026-12-26 16:40:57 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (2310 files: lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-27 23:54:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981910** (`2026-12-28 00:15:05 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 20:59:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981741** (`2026-12-26 21:14:23 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_riesz_means_below_order_one/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 00:26:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981913** (`2026-12-28 01:01:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
