# What to read

This folder proves in Lean 4 selected steps of the paper, stated with Lean's mathematical library (Mathlib). Theorems A–D themselves are not formalized here: they rest on hyperkähler varieties, cubic fourfolds and abelian varieties, their Hodge and ℓ-adic cohomology, the Mumford–Tate conjecture, Kuga–Satake correspondences and the cited motivic results, the Looijenga–Lunts–Verbitsky Lie algebra, potential automorphy, automorphic L-functions and their functional equations, and Weil–Deligne parameters. The rows below are the paper's own algebraic, group-theoretic and combinatorial steps.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [StrongTateHK/Defs.lean](StrongTateHK/Defs.lean) and the statements in [StrongTateHK/Paper/Statements.lean](StrongTateHK/Paper/Statements.lean).

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [StrongTateHK/Paper/Statements.lean](StrongTateHK/Paper/Statements.lean) are the exact claims. No result of another paper is assumed, and no computer calculation is used.

§2.1, the embedding (2.1):

- `sec2_1_hyperbolic_basis`: in each of three hyperbolic planes e·e = f·f = 0 and e·f = 1, and different planes are orthogonal.
- `sec2_1_quadratic_embedding`: over a field with 2 invertible, every quadratic form on a space of dimension at most three, degenerate or not, embeds isometrically into the three hyperbolic planes by an injective linear map.
- `sec2_1_diagonal_embedding`: over a field with 2 invertible, x ↦ Σ x_i (e_i + (a_i/2) f_i) is an injective linear isometry from the diagonal form Σ a_i x_i² in three coordinates into the three hyperbolic planes; a lower dimension is the case of zero padding.

§§2.3 and 3.1, scalars and isometries:

- `sec2_3_commutant_scalar`: an operator commuting with the full matrix algebra is a scalar.
- `sec3_1_scalar_sign`: a scalar preserving a nonzero bilinear form squares to one.
- `sec3_1_odd_split`: in odd dimension, every isometry g of a nondegenerate bilinear form over a field equals (det g) g₊ with det g = ±1 and g₊ = (det g) g of determinant one, and this decomposition is unique.
- `formula_3_3`: in odd dimension, if s is multiplicative on isometries of determinant one, then g ↦ (det g)^i s(g₊) is multiplicative on all isometries.

§4.3, the dihedral plane:

- `sec4_3_dihedral_relations`: the quarter turn r and the reflection s of the rational plane satisfy r⁴ = 1, r² ≠ 1, s² = 1 and s r s = r³.
- `sec4_3_commutant`: a rational 2 × 2 matrix commuting with r and s is a scalar.
- `sec4_3_quarter_turn`: r has no rational eigenvector.
- `sec4_3_subdirect`: a rational subspace of the product of two copies of the plane, stable under the simultaneous quarter turn (r, r) and the simultaneous reflection (s, s), that projects onto both copies is the full product or the graph of a nonzero rational scalar.
- `sec4_3_pair`: a rational subspace stable under the simultaneous quarter turn and reflection that contains one pair (x, y) with x and y linearly independent is the full product.
- `sec4_3_hodge_lines`: a rational subspace stable under the simultaneous quarter turn and reflection that contains the pair of directions ((1,1), (1,−1)), or ((1,0), (0,1)), or a diagonal paired with an axis, is the full product.

§4.5, the group calculation for (4.2):

- `formula_4_2_unimodular`: for integer weights λ_0, …, λ_t, a unimodular integral column operation carries (λ_i) to (d, 0, …, 0), d = gcd λ_i.
- `formula_4_2_matrix`: one unimodular integral matrix U, the same for every abelian group A, satisfies Σ λ_i (U y)_i = 0 if and only if d y_0 = 0.
- `formula_4_2`: for every abelian group A, the kernel of A^{t+1} → A, x ↦ Σ λ_i x_i, is isomorphic to A^t × A[d].

§5.1, the finite test:

- `sec5_1_subgroup`, `sec5_1_prod`: having an abelian normal subgroup with nilpotent quotient passes to subgroups and to products.
- `sec5_1_elementary_nilpotent`: a finite p-elementary group (a p-group times a commuting cyclic group of order prime to p) is nilpotent.
- `sec5_1_elementary_map`: the image of a finite p-elementary group under a surjective homomorphism is p-elementary.
- `sec5_1_sufficient`: if G/N_P is nilpotent and N_R ∩ N_P is abelian, every subgroup J ⊇ N_R with J/N_R nilpotent has an abelian normal subgroup with nilpotent quotient.

§5.3, nilpotent projective images:

- `sec5_3_central_nilpotent`: a central extension of a nilpotent group is nilpotent.
- `sec5_3_subnormal`: every subgroup of a finite nilpotent group is subnormal.
- `semisimple_of_finite_projective`: let π map G to a finite group. If ker π acts by scalars in a representation over a field of characteristic zero, the representation is semisimple.
- `monomial_of_nilpotent_projective`: let π map G to a finite nilpotent group. If ker π acts by scalars in a nonzero finite-dimensional irreducible representation over an algebraically closed field, there are a subnormal subgroup H ⊇ ker π of finite index, a character χ of H and a vector v ≠ 0 on which H acts by χ, such that for every choice of coset representatives the translates of v form a basis: the representation is induced from a line.

§5.4, the subgroup and matrix calculations for the example:

- `sec5_4_normal`: in a group generated by x, y, u with x^p = y^p = 1 (p odd), z = [x, y] central and u inverting x and y, a normal subgroup containing u or zu is the whole group.
- `sec5_4_subnormal`: the same for a subnormal subgroup containing a conjugate of u or of zu.
- `sec5_4_linear_character`: every linear character takes the same value at u and zu.
- `formula_5_6`: over a field with a primitive p-th root of unity ζ, p odd, the matrices (5.6) satisfy x^p = y^p = 1, x y = z y x, z central, u² = 1, u x u = x^{p−1}, u y u = y^{p−1}, and the trace is 1 at u and ζ at zu.
- `formula_5_6_irreducible`: a subspace stable under the matrices x and y of (5.6) is zero or everything.
- `sec5_4_virtual_obstruction`: over a field of characteristic zero with a primitive p-th root of unity ζ, p odd and p > 1, for a finite group with the relations above and a representation T with T(z), T(u) the matrices of (5.6), the character of T is not in the span, over the field, of the characters (1/|H|) Σ_g χ°(g a g⁻¹) induced from linear characters χ of subnormal subgroups H (H = G included), where χ° is χ extended by zero outside H.
- `sec5_4_virtual_witness`: the example exists: for every odd p > 1 and every field of characteristic zero with a primitive p-th root of unity, the invertible matrices generated by (5.6) form a finite group with elements x, y, z, u satisfying all the relations above, z ≠ 1, realized by the matrices of (5.6).

§6.4, abelian surfaces:

- `sec6_4_central_cyclic`: a central extension of a cyclic group is abelian.
- `sec6_4_congruence_kernel`: for every prime p, the kernel of reduction GL_n(ℤ/p^{k+1}) → GL_n(𝔽_p) is a p-group.

§7.2, strings of exponents:

- `sec7_2_count`: for each bounded type, the multiplicity of the doubled exponent m ≥ 0 in the support minus that of m + 2 is the number of strings of length m + 1.
- `sec7_2_support_determines`: two multisets of strings with the same support, counted with multiplicity for each type, are equal.
- `sec7_2_center_zero`: a real number of absolute value below 1/2 whose double is an integer is zero.

§7.5, local factors:

- `sec7_5_sign`: (−1)^{d(f−1)} (−1)^{df} = (−1)^d for f ≥ 1.
- `sec7_5_real_traces`: on the a-th symmetric power of a plane, an operator with eigenvalues i, −i has trace (−1)^{a/2} for a even and 0 for a odd; an involution with eigenvalues 1, −1 has trace 1 for a even and 0 for a odd.
- `sec7_5_swap_det`: for a diagonal return operator with eigenvalues x_i, the tensor swap T(e_i ⊗ e_j) = x_j e_j ⊗ e_i squares to x_i x_j on e_i ⊗ e_j, and det(1 − tT) = ∏_i (1 − x_i t) ∏_{i<j} (1 − x_i x_j t²), over any commutative ring.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps: the isometry statements of §3.1 hold over any field, in any odd dimension and for any nondegenerate bilinear form, not only for the Beauville–Bogomolov form in dimension 23; (4.2) holds for any integer weights and any abelian group; the congruence kernel is a p-group for every prime p, not only p = 2; the sufficient condition of §5.1 holds for every subgroup with nilpotent image, elementary subgroups being a case; the example of §5.4 is stated for any group with the given relations. The step of §5.3 that is used for Galois representations is proved for representations of an arbitrary group with a finite nilpotent projective quotient. The translation of these steps into statements about Galois groups, fields of definition and cohomology is the paper's and is not formalized here.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `StrongTateHK/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. It does not check that the Lean statements match the paper; [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and the summaries above record that correspondence.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 40 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats the check for all 40.
- The Lean kernel replayed the 16 modules containing declarations. The root module contains imports only.
- The export of the whole library (26,688 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. All seven passed.
- `lake comparator` on the 40 theorems, standard and `--paranoid`, with NanoDa 0.4.32; the `--paranoid` run also used `leanchecker-paranoid`, `lean4lean`, the bundled NanoDa, `con-leche` and `con-ron`. Both runs ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
