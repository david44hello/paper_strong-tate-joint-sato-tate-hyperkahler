# Strong Tate Conjecture Proved for Small Transcendental Cohomology of Cubic Fourfolds and Their Hyperkähler Cousins

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/LGUQV.HZRSL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567662  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25321957  
**Hexagon:** https://hexagonmath.org/2612.03675  

## Summary

We prove the strong Tate conjecture, completed functional equations, and full Chebotarev–Sato–Tate laws for every tensor power of small transcendental cohomology (rank at most 4) of projective hyperkähler varieties of K3 Hilbert scheme type, smooth cubic fourfolds, generalized Kummer varieties, and O'Grady sixfold/tenfold resolutions over `ℚ`, together with whole-cohomology divisor tests and mixed product theorems.

## Repository Contents

- `paper/strong_tate_joint_sato_tate_hyperkahler_v2.pdf` — Frozen `v2` manuscript PDF (29 pages).
- `paper/strong_tate_joint_sato_tate_hyperkahler_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_strong-tate-joint-sato-tate-hyperkahler/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_strong-tate-joint-sato-tate-hyperkahler/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong-tate-joint-sato-tate-hyperkahler/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 40 checked statements (hyperbolic-plane quadratic embeddings of dimension at most three in Section 2.1, the scalar commutant step in Section 2.3, odd-dimension isometry splitting and extended action (3.3) in Section 3.1, dihedral-plane and two-copy invariant-subspace lemmas in Section 4.3, unimodular kernel decomposition (4.2) in Section 4.5, subgroup/product/elementary closure and sufficient condition for the finite test in Section 5.1, nilpotent central extensions, subnormality, semisimplicity, and monomial line induction in Section 5.3, the matrix counterexample (5.6) and virtual-induction obstruction in Section 5.4, central cyclic extensions and congruence kernels in Section 6.4, multiset string recovery in Section 7.2, and permutation signs, real traces, and tensor-swap determinants in Section 7.5) are proved unconditionally using only Lean's three standard axioms. Theorems A–D themselves, hyperkähler and cubic cohomology rings, LLV decompositions, Kuga–Satake correspondences, Mumford–Tate and Faltings inputs, potential automorphy, automorphic L-functions, and Wiener–Ikehara equidistribution are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:50:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
