# Kernel axiom audit

Lean reported dependencies for 40 distinct declarations in 40 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 29.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `StrongTateHK.formula_3_3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.formula_4_2` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.formula_4_2_matrix` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.formula_4_2_unimodular` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.formula_5_6` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.formula_5_6_irreducible` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.monomial_of_nilpotent_projective` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec2_1_diagonal_embedding` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec2_1_hyperbolic_basis` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec2_1_quadratic_embedding` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec2_3_commutant_scalar` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec3_1_odd_split` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec3_1_scalar_sign` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec4_3_commutant` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec4_3_dihedral_relations` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec4_3_hodge_lines` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec4_3_pair` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec4_3_quarter_turn` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec4_3_subdirect` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_1_elementary_map` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_1_elementary_nilpotent` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_1_prod` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_1_subgroup` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_1_sufficient` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_3_central_nilpotent` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_3_subnormal` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_4_linear_character` | 47 | `propext` |
| `StrongTateHK.sec5_4_normal` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_4_subnormal` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_4_virtual_obstruction` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec5_4_virtual_witness` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec6_4_central_cyclic` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec6_4_congruence_kernel` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec7_2_center_zero` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec7_2_count` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec7_2_support_determines` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec7_5_real_traces` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.sec7_5_sign` | 64 | `Quot.sound`, `propext` |
| `StrongTateHK.sec7_5_swap_det` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongTateHK.semisimple_of_finite_projective` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
