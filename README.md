# Strong Tate Conjecture Proved for Small Transcendental Cohomology of Cubic Fourfolds and Their Hyperkähler Cousins

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Strong Tate Conjecture Proved for Small Transcendental Cohomology of Cubic Fourfolds and Their Hyperkähler Cousins*.

## Summary

For projective hyperkähler varieties over `ℚ` of K3 Hilbert scheme type, smooth cubic fourfolds, generalized Kummer varieties, and O'Grady sixfolds and tenfolds whose transcendental cohomology `T` in degree two (or degree four for cubic fourfolds) has rank at most four, we prove the strong Tate conjecture for every tensor power of `T`, together with completed functional equations (including monodromy at bad primes) and full Chebotarev–Sato–Tate laws. Subject to an explicit divisor test, we establish the strong Tate conjecture in every codimension of every power for K3 Hilbert schemes, O'Grady tenfolds, cubic fourfolds with their Fano varieties of lines, crepant resolutions of OG6-varieties, and mixed products (reaching transcendental rank five for algebraicity of Tate classes).

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/strong_tate_joint_sato_tate_hyperkahler_v1.pdf` | Frozen `v1` manuscript PDF (30 pages) |
| `paper/strong_tate_joint_sato_tate_hyperkahler.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`StrongTateHK`, `40` unconditional `PROVED` declarations across `19` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`40` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems A–D kept in paper):** Key algebraic and group-theoretic steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the embedding (2.1) of quadratic spaces of dimension at most three, odd-dimension isometry splitting and extended action (3.3), the dihedral plane and invariant subspaces in Section 4.3, group calculation (4.2), the Section 5.1 finite test, nilpotence/subnormality/line-induction in Section 5.3, the Section 5.4 matrix counterexample (5.6), Section 6.4 congruence kernels, Section 7.2 string recovery, and Section 7.5 signs, real traces, and tensor swap. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
