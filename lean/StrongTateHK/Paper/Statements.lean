-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import StrongTateHK.Proofs.Witness
public import StrongTateHK.Proofs.Virtual
public import StrongTateHK.Proofs.Quadratic
public import StrongTateHK.Proofs.DihedralPair
public import StrongTateHK.Proofs.Matrices
public import StrongTateHK.Proofs.TensorSwap
public import StrongTateHK.Proofs.Algebra
public import StrongTateHK.Proofs.FiniteTest
public import StrongTateHK.Proofs.Averaging
public import StrongTateHK.Proofs.Weighted
public import StrongTateHK.Proofs.Strings
public import StrongTateHK.Proofs.Monomial
public import StrongTateHK.Proofs.Irreducible
public import StrongTateHK.Proofs.Congruence
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Statements

One theorem per formalized claim of the paper *The strong Tate conjecture and joint Sato–Tate laws
for powers of hyperkähler varieties and cubic fourfolds*. Each docstring names the section and
formula of the paper. Theorems A–D, the propositions of §§2.1 and 3.1, and the arguments of
§§3.2–3.4, 4.2–4.4, 5.2–5.3, 6 and 7–8 rest on hyperkähler and abelian varieties, Hodge and
Galois representations, the Mumford–Tate conjecture, motives, potential automorphy and
automorphic L-functions, which are not formalized here; `CLAIM_MAP.tsv` records what is outside
the formalization. The statements below are the paper's own algebraic, group-theoretic and
combinatorial steps.
-/

@[expose] public section

open Matrix

namespace StrongTateHK

/-! ## §5.1 The finite test -/

/-- §5.1: having an abelian normal subgroup with nilpotent quotient passes to subgroups. -/
theorem sec5_1_subgroup {G : Type*} [Group G] (H : Subgroup G) (h : AbelianByNilpotent G) :
    AbelianByNilpotent H :=
  sec5_1_subgroup_proof H h

/-- §5.1: having an abelian normal subgroup with nilpotent quotient passes to products. -/
theorem sec5_1_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] (h₁ : AbelianByNilpotent G₁)
    (h₂ : AbelianByNilpotent G₂) : AbelianByNilpotent (G₁ × G₂) :=
  sec5_1_prod_proof h₁ h₂

/-- §5.1: a finite elementary group (a `p`-group times a cyclic group of order prime to `p`) is
nilpotent. -/
theorem sec5_1_elementary_nilpotent {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : IsElementary p G) : Group.IsNilpotent G :=
  sec5_1_elementary_nilpotent_proof h

/-- §5.1: the image of a finite elementary group is elementary. -/
theorem sec5_1_elementary_map {G H : Type*} [Group G] [Group H] [Finite G] {p : ℕ}
    [Fact p.Prime] (f : G →* H) (hf : Function.Surjective f) (h : IsElementary p G) :
    IsElementary p H :=
  sec5_1_elementary_map_proof f hf h

/-- §5.1, the sufficient condition: if `G / N_P` is nilpotent (`P/F` nilpotent) and the action
becomes abelian over `RP` (`N_R ∩ N_P` abelian), then every subgroup `J ⊇ N_R` with nilpotent
image in `G / N_R` (in particular an elementary one, by `sec5_1_elementary_nilpotent`) has an
abelian normal subgroup with nilpotent quotient. -/
theorem sec5_1_sufficient {G : Type*} [Group G] (NR NP : Subgroup G) [NR.Normal] [NP.Normal]
    (hP : Group.IsNilpotent (G ⧸ NP)) (hab : ∀ a ∈ NR ⊓ NP, ∀ b ∈ NR ⊓ NP, a * b = b * a)
    (J : Subgroup G) (hJ : NR ≤ J) (hJnil : Group.IsNilpotent (J ⧸ NR.subgroupOf J)) :
    AbelianByNilpotent J :=
  sec5_1_sufficient_proof NR NP hP hab J hJ hJnil

/-! ## §2.1 The embedding (2.1) -/

/-- §2.1: in each hyperbolic plane `e·e = f·f = 0` and `e·f = 1`, and different planes are
orthogonal. -/
theorem sec2_1_hyperbolic_basis {K : Type*} [CommRing K] (i j : Fin 3) :
    hyp3 (Pi.single i ((1 : K), 0)) (Pi.single j (1, 0)) = 0 ∧
    hyp3 (Pi.single i ((0 : K), 1)) (Pi.single j (0, 1)) = 0 ∧
    hyp3 (Pi.single i ((1 : K), 0)) (Pi.single j (0, 1)) = if i = j then 1 else 0 :=
  sec2_1_hyperbolic_basis_proof i j

/-- §2.1, (2.1): every diagonal space of dimension at most three embeds isometrically into the
three hyperbolic planes, by `e_i ↦ e_i + (a_i / 2) f_i` (three coordinates; a lower dimension is the
case of zero padding). -/
theorem sec2_1_diagonal_embedding {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : Fin 3 → K) :
    Function.Injective (diagEmbed a) ∧
    (∀ x y, diagEmbed a (x + y) = diagEmbed a x + diagEmbed a y) ∧
    (∀ (c : K) x, diagEmbed a (c • x) = c • diagEmbed a x) ∧
    ∀ x y, hyp3 (diagEmbed a x) (diagEmbed a y) = ∑ i, a i * x i * y i :=
  sec2_1_diagonal_embedding_proof h2 a

/-- §2.1, (2.1) in rank at most three: over a field with 2 invertible, every quadratic form on a
space of dimension at most three (degenerate or not) embeds isometrically into the three hyperbolic
planes by an injective linear map. -/
theorem sec2_1_quadratic_embedding {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (hd : Module.finrank K V ≤ 3)
    (Q : QuadraticForm K V) :
    ∃ f : V →ₗ[K] (Fin 3 → K × K), Function.Injective f ∧ ∀ v, hyp3 (f v) (f v) = Q v :=
  sec2_1_quadratic_embedding_proof h2 hd Q

/-! ## §§2.3 and 3.1 Scalars and isometries -/

/-- §2.3: an operator commuting with the full matrix algebra is a scalar. -/
theorem sec2_3_commutant_scalar {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (h : ∀ B : Matrix n n K, A * B = B * A) : ∃ c : K, A = scalar n c :=
  sec2_3_commutant_scalar_proof A h

/-- §3.1: a scalar preserving a nonzero bilinear form squares to one. -/
theorem sec3_1_scalar_sign {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hB : B ≠ 0) (c : K)
    (hc : ∀ v w, B (c • v) (c • w) = B v w) : c ^ 2 = 1 :=
  sec3_1_scalar_sign_proof B hB c hc

/-- §3.1: in odd dimension every isometry `g` of a nondegenerate form is `(det g) g₊` with
`det g = ±1` and `g₊ = (det g) g` a special isometry, and this decomposition is unique. -/
theorem sec3_1_odd_split {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (hodd : Odd (Fintype.card n)) (M g : Matrix n n K) (hM : M.det ≠ 0) (hg : IsIsometry M g) :
    (g.det = 1 ∨ g.det = -1) ∧ IsIsometry M (g.det • g) ∧ (g.det • g).det = 1 ∧
    g = g.det • (g.det • g) ∧
    ∀ (ε : K) (h : Matrix n n K), (ε = 1 ∨ ε = -1) → h.det = 1 → g = ε • h →
      ε = g.det ∧ h = g.det • g :=
  sec3_1_odd_split_proof hodd M g hM hg

/-- §3.1, (3.3): in odd dimension, if `s` is multiplicative on special isometries, then
`g ↦ (det g)^i s(g₊)` is multiplicative on all isometries. -/
theorem formula_3_3 {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [AddCommGroup V]
    [Module K V] (hodd : Odd (Fintype.card n)) (M : Matrix n n K) (hM : M.det ≠ 0)
    (s : Matrix n n K → Module.End K V)
    (hs : ∀ a b, IsIsometry M a → IsIsometry M b → a.det = 1 → b.det = 1 → s (a * b) = s a * s b)
    (i : ℕ) (g h : Matrix n n K) (hg : IsIsometry M g) (hh : IsIsometry M h) :
    (g * h).det ^ i • s ((g * h).det • (g * h)) =
      (g.det ^ i • s (g.det • g)) * (h.det ^ i • s (h.det • h)) :=
  formula_3_3_proof hodd M hM s hs i g h hg hh

/-! ## §4.3 The dihedral plane -/

/-- §4.3: the quarter turn and the reflection generate a dihedral group of order eight acting on
the rational plane. -/
theorem sec4_3_dihedral_relations :
    quarterTurn ^ 4 = 1 ∧ quarterTurn ^ 2 ≠ 1 ∧ reflection ^ 2 = 1 ∧
    reflection * quarterTurn * reflection = quarterTurn ^ 3 :=
  sec4_3_dihedral_relations_proof

/-- §4.3: the equivariant endomorphisms of the dihedral plane are rational scalars. -/
theorem sec4_3_commutant (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h₁ : A * quarterTurn = quarterTurn * A) (h₂ : A * reflection = reflection * A) :
    ∃ c : ℚ, A = scalar (Fin 2) c :=
  sec4_3_commutant_proof A h₁ h₂

/-- §4.3: the quarter turn has no rational eigenline, so the plane is rationally irreducible. -/
theorem sec4_3_quarter_turn (v : Fin 2 → ℚ) (c : ℚ) (h : quarterTurn *ᵥ v = c • v) : v = 0 :=
  sec4_3_quarter_turn_proof v c h

/-- §4.3: a rational submodule of two copies of the dihedral plane that projects onto both copies is
everything or the graph of a nonzero rational scalar. -/
theorem sec4_3_subdirect (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (h₁ : ∀ x, ∃ y, (x,y) ∈ W) (h₂ : ∀ y, ∃ x, (x,y) ∈ W) :
    W = ⊤ ∨ ∃ c : ℚ, c ≠ 0 ∧ ∀ x y, (x,y) ∈ W ↔ y = c • x :=
  sec4_3_subdirect_proof W hJ hF h₁ h₂

/-- §4.3: a rational submodule of two copies of the dihedral plane containing a pair of
nonproportional vectors is everything. -/
theorem sec4_3_pair (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (x y : Fin 2 → ℚ) (hxy : (x,y) ∈ W) (hne : x 0 * y 1 ≠ x 1 * y 0) :
    W = ⊤ :=
  sec4_3_pair_proof W hJ hF x y hxy hne

/-- §4.3: a rational submodule containing one of the joint Hodge directions of two nonisogenous
factors (two diagonals, two axes, or a diagonal and an axis) is everything, so it is not the graph
of a scalar. -/
theorem sec4_3_hodge_lines (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (h : (![1,1], ![1,-1]) ∈ W ∨ (![1,0], ![0,1]) ∈ W ∨
      ∃ a : ℚ, (a = 1 ∨ a = -1) ∧ ((![1,a], ![1,0]) ∈ W ∨ (![1,a], ![0,1]) ∈ W)) :
    W = ⊤ :=
  sec4_3_hodge_lines_proof W hJ hF h

/-! ## §4.5 The fixed loci (4.2) -/

/-- §4.5, (4.2): a unimodular integral column operation carries the row `(λ_i)` to
`(d, 0, …, 0)` with `d = gcd λ_i`. -/
theorem formula_4_2_unimodular (t : ℕ) (lam : Fin (t + 1) → ℤ) :
    ∃ U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ, IsUnit U.det ∧
      lam ᵥ* U = Pi.single 0 (Finset.univ.gcd lam) :=
  formula_4_2_unimodular_proof t lam

/-- §4.5, (4.2), the integral form: one unimodular integral matrix `U`, the same for every abelian
group `A`, identifies `y ↦ U y` the subgroup `{y : d y₀ = 0}` of `A^{t+1}` with the kernel of
`x ↦ ∑ λ_i x_i`. No choice of torsion point is involved. -/
theorem formula_4_2_matrix (t : ℕ) (lam : Fin (t + 1) → ℤ) :
    ∃ U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ, IsUnit U.det ∧
      ∀ (A : Type) [AddCommGroup A] (y : Fin (t + 1) → A),
        weightedSum lam (fun i => ∑ j, U i j • y j) = 0 ↔ Finset.univ.gcd lam • y 0 = 0 :=
  formula_4_2_matrix_proof t lam

/-- §4.5, (4.2): `ker(A^{t+1} → A, x ↦ ∑ λ_i x_i) ≅ A^t × A[d]` with `d = gcd λ_i`. -/
theorem formula_4_2 {A : Type*} [AddCommGroup A] (t : ℕ) (lam : Fin (t + 1) → ℤ) :
    Nonempty ((weightedSum (A := A) lam).ker ≃+
      (Fin t → A) × AddSubgroup.torsionBy A (Finset.univ.gcd lam)) :=
  formula_4_2_proof t lam

/-! ## §§5.3 and 6.4 Small group facts -/

/-- §5.3: a central extension of a nilpotent group is nilpotent. -/
theorem sec5_3_central_nilpotent {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (h : Group.IsNilpotent (G ⧸ Z)) : Group.IsNilpotent G :=
  sec5_3_central_nilpotent_proof Z hZ h

/-- §5.3: every subgroup of a finite nilpotent group is subnormal. -/
theorem sec5_3_subnormal {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G) : H.IsSubnormal :=
  sec5_3_subnormal_proof H

/-- §5.3: let `π` map `G` to a finite nilpotent group `Q`. If `ker π` acts by scalars in a nonzero
finite-dimensional irreducible representation over an algebraically closed field, the
representation is induced from a line: there are a subnormal subgroup `H ⊇ ker π` of finite index,
a character `χ` of `H` and a vector `v ≠ 0` on which `H` acts by `χ`, such that for every choice
of coset representatives the translates of `v` form a basis. -/
theorem monomial_of_nilpotent_projective
    {k V G Q : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] [Group G] [Group Q] [Finite Q] [Group.IsNilpotent Q]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ] (π : G →* Q)
    (hπ : ∀ g ∈ π.ker, ∃ c : k, ∀ x : V, ρ g x = c • x) :
    ∃ (H : Subgroup G) (χ : H →* kˣ) (v : V),
      π.ker ≤ H ∧ H.FiniteIndex ∧ H.IsSubnormal ∧ v ≠ 0 ∧
      (∀ h : H, ρ h.val v = (χ h : k) • v) ∧
      ∀ s : G ⧸ H → G, (∀ i, (s i : G ⧸ H) = i) →
        LinearIndependent k (fun i => ρ (s i) v) ∧
        Submodule.span k (Set.range fun i => ρ (s i) v) = ⊤ :=
  monomial_of_nilpotent_projective_proof ρ π hπ

/-- §5.3: complete reducibility by averaging. Let `π` map `G` to a finite group `Q`. If `ker π` acts
by scalars in a representation over a field of characteristic zero, the representation is
semisimple (average a projection over the finite quotient; scalars commute with it). -/
theorem semisimple_of_finite_projective {k V G Q : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Group G] [Group Q] [Finite Q]
    (ρ : Representation k G V) (π : G →* Q)
    (hπ : ∀ g ∈ π.ker, ∃ c : k, ∀ x : V, ρ g x = c • x) :
    ρ.IsSemisimpleRepresentation :=
  semisimple_of_finite_projective_proof ρ π hπ

/-- §6.4: a central extension of a cyclic group is abelian. -/
theorem sec6_4_central_cyclic {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (h : IsCyclic (G ⧸ Z)) : ∀ a b : G, a * b = b * a :=
  sec6_4_central_cyclic_proof Z hZ h

/-- §6.4: the kernel of reduction `GL_n(ℤ/p^{k+1}) → GL_n(𝔽_p)` is a `p`-group (the successive
congruence kernels; for `p = 2` the field of `2^k`-torsion over full rational `2`-torsion). -/
theorem sec6_4_congruence_kernel (p : ℕ) [Fact p.Prime] (k : ℕ) (n : Type*) [Fintype n]
    [DecidableEq n] :
    IsPGroup p (GeneralLinearGroup.map (n := n)
      (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p))).ker :=
  sec6_4_congruence_kernel_proof p k n

/-! ## §5.4 The example -/

/-- §5.4: in a group generated by `x, y, u` with `x^p = y^p = 1` (`p` odd), `z = [x, y]` central
and `u` inverting `x` and `y`, a normal subgroup containing `u` or `zu` is the whole group. -/
theorem sec5_4_normal {G : Type*} [Group G] {p : ℕ} (hp : Odd p) {x y z u : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z = x * y * x⁻¹ * y⁻¹)
    (hzc : ∀ g : G, g * z = z * g) (hux : u * x * u⁻¹ = x⁻¹) (huy : u * y * u⁻¹ = y⁻¹)
    (hgen : Subgroup.closure {x, y, u} = ⊤) (N : Subgroup G) [N.Normal]
    (hN : u ∈ N ∨ z * u ∈ N) : N = ⊤ :=
  sec5_4_normal_proof hp hx hy hz hzc hux huy hgen N hN

/-- §5.4: the same holds for subnormal subgroups containing a conjugate of `u` or of `zu`. -/
theorem sec5_4_subnormal {G : Type*} [Group G] {p : ℕ} (hp : Odd p) {x y z u : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z = x * y * x⁻¹ * y⁻¹)
    (hzc : ∀ g : G, g * z = z * g) (hux : u * x * u⁻¹ = x⁻¹) (huy : u * y * u⁻¹ = y⁻¹)
    (hgen : Subgroup.closure {x, y, u} = ⊤) (H : Subgroup G) (hH : H.IsSubnormal)
    (hu : ∃ g : G, g * u * g⁻¹ ∈ H ∨ g * (z * u) * g⁻¹ ∈ H) : H = ⊤ :=
  sec5_4_subnormal_proof hp hx hy hz hzc hux huy hgen H hH hu

/-- §5.4: every linear character takes the same value at `u` and `zu`, `z = [x, y]` being a
commutator. -/
theorem sec5_4_linear_character {G M : Type*} [Group G] [CommGroup M] (χ : G →* M)
    (x y u : G) : χ (x * y * x⁻¹ * y⁻¹ * u) = χ u :=
  sec5_4_linear_character_proof χ x y u

/-- §5.4, (5.6): the matrices satisfy the relations of the group, and the trace is `1` at `u` and
`ζ` at `zu`. -/
theorem formula_5_6 {K : Type*} [Field K] (p : ℕ) [NeZero p] (hp : Odd p) (ζ : K)
    (hζ : IsPrimitiveRoot ζ p) :
    matX (K := K) p ^ p = 1 ∧ matY p ζ ^ p = 1 ∧
    matX p * matY p ζ = matZ p ζ * matY p ζ * matX p ∧
    (∀ g : Matrix (ZMod p) (ZMod p) K, g * matZ p ζ = matZ p ζ * g) ∧
    matU (K := K) p * matU p = 1 ∧ matU p * matX (K := K) p * matU p = matX p ^ (p - 1) ∧
    matU p * matY p ζ * matU p = matY p ζ ^ (p - 1) ∧
    trace (matU (K := K) p) = 1 ∧ trace (matZ p ζ * matU p) = ζ :=
  formula_5_6_proof p hp ζ hζ

/-- §5.4, (5.6): the representation is irreducible, already under `x` and `y` (the distinct
diagonal weights of `y` and the shift `x`). -/
theorem formula_5_6_irreducible {K : Type*} [Field K] (p : ℕ) [NeZero p] (ζ : K)
    (hζ : IsPrimitiveRoot ζ p) (W : Submodule K (ZMod p → K))
    (hx : ∀ v ∈ W, matX p *ᵥ v ∈ W) (hy : ∀ v ∈ W, matY p ζ *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  formula_5_6_irreducible_proof p ζ hζ W hx hy

/-- §5.4: for a finite group with the relations of the example and a representation `T` with
`T z, T u` the matrices (5.6), the character of `T` is not in the span, even over the field, of the
characters induced from linear characters of subnormal subgroups (`H = G` included, giving the
linear characters of the group); the induced character is `(1/|H|) ∑_g χ°(g a g⁻¹)`. -/
theorem sec5_4_virtual_obstruction {K G : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    {p : ℕ} [NeZero p] (hp : Odd p) (hp1 : 1 < p) {x y z u : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z = x * y * x⁻¹ * y⁻¹)
    (hzc : ∀ g : G, g * z = z * g) (hux : u * x * u⁻¹ = x⁻¹) (huy : u * y * u⁻¹ = y⁻¹)
    (hgen : Subgroup.closure {x, y, u} = ⊤) (ζ : K) (hζ : IsPrimitiveRoot ζ p)
    (T : G →* Matrix (ZMod p) (ZMod p) K) (hzT : T z = matZ p ζ) (huT : T u = matU p) :
    (fun g => trace (T g)) ∉ Submodule.span K {φ : G → K |
      ∃ (H : Subgroup G) (χ : H →* Kˣ) (f : G → K), H.IsSubnormal ∧
        (∀ h : H, f h.val = (χ h : K)) ∧ (∀ g ∉ H, f g = 0) ∧
        ∀ a, φ a = (Nat.card H : K)⁻¹ * ∑ g : G, f (g * a * g⁻¹)} :=
  sec5_4_virtual_obstruction_proof hp hp1 hx hy hz hzc hux huy hgen ζ hζ T hzT huT

/-- §5.4: the hypotheses of `sec5_4_virtual_obstruction` are met. For every odd `p > 1` and every
field of characteristic zero with a primitive `p`-th root of unity `ζ`, the invertible matrices
generated by the matrices (5.6) form a finite group with elements `x, y, z, u` satisfying all the
relations, `z ≠ 1`, and the inclusion `T` realizes the four matrices. -/
theorem sec5_4_virtual_witness {K : Type*} [Field K] [CharZero K] {p : ℕ} [NeZero p]
    (hp : Odd p) (hp1 : 1 < p) (ζ : K) (hζ : IsPrimitiveRoot ζ p) :
    ∃ (G : Subgroup (Matrix (ZMod p) (ZMod p) K)ˣ) (x y z u : G)
      (T : G →* Matrix (ZMod p) (ZMod p) K),
      Finite G ∧ Function.Injective T ∧ x ^ p = 1 ∧ y ^ p = 1 ∧ u ^ 2 = 1 ∧
      z = x * y * x⁻¹ * y⁻¹ ∧ (∀ g : G, g * z = z * g) ∧
      u * x * u⁻¹ = x⁻¹ ∧ u * y * u⁻¹ = y⁻¹ ∧ Subgroup.closure {x, y, u} = ⊤ ∧
      T x = matX p ∧ T y = matY p ζ ∧ T z = matZ p ζ ∧ T u = matU p ∧ z ≠ 1 :=
  sec5_4_virtual_witness_proof hp hp1 ζ hζ

/-! ## §7.2 Strings of exponents -/

/-- §7.2: the multiplicity of the doubled exponent `m ≥ 0` minus that of `m + 2` counts the strings
of length `m + 1`, for each bounded type. -/
theorem sec7_2_count {α : Type*} [DecidableEq α] (S : Multiset (α × ℕ)) (ρ : α) (m : ℕ) :
    ((support S).count (ρ, (m : ℤ)) : ℤ) - (support S).count (ρ, (m : ℤ) + 2) = S.count (ρ, m) :=
  sec7_2_count_proof S ρ m

/-- §7.2: the common support, with multiplicities, determines the strings: two multisets of
strings with the same support are equal. -/
theorem sec7_2_support_determines {α : Type*} [DecidableEq α] (S S' : Multiset (α × ℕ))
    (h : support S = support S') : S = S' :=
  sec7_2_support_determines_proof S S' h

/-- §7.2: a center in `(-1/2, 1/2)` that is a half-integer is zero. -/
theorem sec7_2_center_zero (c : ℝ) (hc : |c| < 1 / 2) (hk : ∃ k : ℤ, 2 * c = k) : c = 0 :=
  sec7_2_center_zero_proof c hc hk

/-! ## §7.5 Signs and traces at real places -/

/-- §7.5: the permutation sign `(-1)^{d(f-1)}` times `(-1)^{df}` equals `(-1)^d`. -/
theorem sec7_5_sign {R : Type*} [Ring R] (d f : ℕ) (hf : 1 ≤ f) :
    (-1 : R) ^ (d * (f - 1)) * (-1) ^ (d * f) = (-1) ^ d :=
  sec7_5_sign_proof d f hf

/-- §7.5: on `Sym^a` of a plane, `j` with eigenvalues `i, -i` has trace `(-1)^{a/2}` for `a` even
and `0` for `a` odd; complex conjugation with eigenvalues `1, -1` has trace `1` and `0`. -/
theorem sec7_5_real_traces (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), Complex.I ^ (a - k) * (-Complex.I) ^ k =
      if Even a then (-1) ^ (a / 2) else 0) ∧
    (∑ k ∈ Finset.range (a + 1), (1 : ℤ) ^ (a - k) * (-1) ^ k = if Even a then 1 else 0) :=
  sec7_5_real_traces_proof a

/-- §7.5: tensor induction at a nonsplit good prime. If the return operator is diagonal with
eigenvalues `x_i`, the tensor swap `T (e_i ⊗ e_j) = x_j e_j ⊗ e_i` squares to `x_i x_j` on
`e_i ⊗ e_j`, and `det(1 - t T)` has one factor `1 - x_i t` for each diagonal line and one factor
`1 - x_i x_j t²` for each two-dimensional block indexed by `i < j`. -/
theorem sec7_5_swap_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (t : R)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (hT : ∀ a b, T a b = if a = b.swap then x b.2 else 0) :
    T ^ 2 = diagonal (fun a => x a.1 * x a.2) ∧
    (1 - t • T).det = (∏ i, (1 - x i * t)) *
      ∏ b : {a : Fin n × Fin n // a.1 < a.2}, (1 - x b.val.1 * x b.val.2 * t ^ 2) :=
  sec7_5_swap_det_proof x t T hT

end StrongTateHK
