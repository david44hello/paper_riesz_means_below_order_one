# A Positive Fraction of Every Drum's Modes Obeys Pólya's (1954) Conjecture, and So Do All Riesz Means from Order 19/20

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/XFBNG.VBRMG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25660978  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25660977

## Abstract

Pólya conjectured in 1954 that the number of Dirichlet eigenvalues of a domain up to any energy is at most the leading term of Weyl's law. Riesz means of order σ replace this count by the sum of the powers (E − λ_j)_+^σ over the eigenvalues λ_j through the energy E, counting ties at order zero, so the conjecture is the case σ = 0, and the corresponding sharp bound is classical for σ ≥ 1. For every open set of finite positive volume in every dimension, we prove this bound with strict inequality for every real order σ ≥ 19/20 at every positive energy. In dimensions at least two we also prove the stronger comparison with the Riesz means of the sequence of Weyl's predictions for the individual eigenvalues, throughout this range. In these dimensions each interval of ranks [N, 16N], N ≥ 2^24, contains at least N/3200 ranks satisfying Pólya's individual eigenvalue bound with a quantitative gain. They occur in blocks of at least N^(1 − 1/d)/1280 consecutive ranks, where d is the dimension. On an energy interval starting at the Weyl prediction of each of these ranks, the strict discrete comparison holds simultaneously at all real orders σ ≥ 0, including the count. The conjecture for every individual eigenvalue remains open. For σ ≥ 1 the deficit in the sharp bound, in units of volume, lies between one and seven times the expected loss of Dirichlet heat content at an exponentially distributed time, whose mean depends only on energy, dimension and order. The lower bound grows when a slit of positive capacity and volume zero is removed. For every nonnegative order the absolute value of this deficit is at most a universal multiple of the heat loss. In the proof a phase estimate for a Fourier commutator controls the excess of the eigenvalue count above the Weyl term by the deficit at order one. Truncating the weight of the Riesz integral on a scale depending on the dimension then gives the orders from 19/20 to one. A second phase comparison with free ends bounds the count from below and gives the positive fraction of individual ranks.

## Contents

- `paper/riesz_means_below_order_one_v1.pdf`: the paper (v1, 19 pages).
- `paper/riesz_means_below_order_one_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 16:10:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981705** (`2026-12-26 16:40:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
