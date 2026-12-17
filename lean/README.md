# Lean proofs: algebraic steps of the strong Tate conjecture for powers of hyperkähler varieties and cubic fourfolds

This folder proves in Lean 4 selected steps of the paper, stated with Lean's mathematical library: the embedding (2.1) of quadratic spaces of dimension at most three into hyperbolic planes, the splitting of isometries in odd dimension and the extended action (3.3), the dihedral plane of §4.3 and its submodules, the group calculation for (4.2), the closure properties and sufficient condition of the finite test of §5.1, the nilpotence, subnormality, complete reducibility and induction from lines of §5.3, the subgroup and matrix calculations for the example of §5.4 and the failure of virtual induction there, the congruence kernels of §6.4, the strings of exponents of §7.2, and the signs, traces and tensor swap of §7.5. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorems A–D themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 40 distinct declarations across 40 mapped rows (29 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
