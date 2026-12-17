-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Definitions

The objects named in the statements: the finite test of §5.1 (groups with an abelian normal
subgroup and nilpotent quotient; elementary groups); the hyperbolic planes and the diagonal
embedding of §2.1; isometries of a bilinear form given by a matrix (§3.1); the weighted sum map of
(4.2); the quarter turn and reflection of the dihedral plane of §4.3; the matrices (5.6) of §5.4;
and the strings of exponents used in the local comparison of §7.2.
-/

@[expose] public section

open Matrix

namespace StrongTateHK

/-! ## §5.1 The finite test -/

/-- §5.1: the group `G` has an abelian normal subgroup with nilpotent quotient. -/
def AbelianByNilpotent (G : Type*) [Group G] : Prop :=
  ∃ (U : Subgroup G) (_ : U.Normal),
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ Group.IsNilpotent (G ⧸ U)

/-- §5.1: `G` is `p`-elementary: the (internal) direct product of a `p`-group `P` and a cyclic
group `C` of order prime to `p`, the two factors commuting elementwise and generating `G`. -/
def IsElementary (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ P C : Subgroup G, IsPGroup p P ∧ IsCyclic C ∧ Nat.Coprime (Nat.card C) p ∧
    (∀ a ∈ P, ∀ b ∈ C, a * b = b * a) ∧ P ⊔ C = ⊤

/-! ## §2.1 Three hyperbolic planes and the diagonal embedding (2.1) -/

/-- The bilinear form of `𝕌 ⊕ 𝕌 ⊕ 𝕌`: in the `i`-th plane the hyperbolic basis `e_i = (1,0)`,
`f_i = (0,1)` has `e_i·e_i = f_i·f_i = 0` and `e_i·f_i = 1`. -/
def hyp3 {K : Type*} [CommRing K] (v w : Fin 3 → K × K) : K :=
  ∑ i, ((v i).1 * (w i).2 + (v i).2 * (w i).1)

/-- §2.1: the map sending the `i`-th basis vector of the diagonal space with values `a i` to
`e_i + (a i / 2) f_i`. -/
def diagEmbed {K : Type*} [Field K] (a : Fin 3 → K) (x : Fin 3 → K) : Fin 3 → K × K :=
  fun i => (x i, x i * (a i / 2))

/-! ## §3.1 Isometries of a bilinear form -/

/-- `g` preserves the bilinear form with Gram matrix `M`: `gᵀ M g = M`. -/
def IsIsometry {n K : Type*} [Fintype n] [CommRing K] (M g : Matrix n n K) : Prop :=
  gᵀ * M * g = M

/-! ## §4.5 The weighted sum map of (4.2) -/

/-- (4.2): the map `A^t → A`, `x ↦ ∑ λ_i x_i`. -/
def weightedSum {A : Type*} [AddCommGroup A] {t : ℕ} (lam : Fin t → ℤ) : (Fin t → A) →+ A :=
  AddMonoidHom.mk' (fun x => ∑ i, lam i • x i) (fun x y => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])

/-! ## §4.3 The dihedral plane -/

/-- §4.3: the quarter turn of the rational plane. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

/-- §4.3: the reflection of the rational plane fixing the first axis. -/
def reflection : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

/-! ## §5.4 The matrices (5.6) on the basis `e_i`, `i ∈ 𝔽_p` -/

section Heisenberg

variable {K : Type*} [Field K] (p : ℕ)

/-- (5.6): `x e_i = e_{i+1}`. -/
def matX : Matrix (ZMod p) (ZMod p) K := fun i j => if i = j + 1 then 1 else 0

/-- (5.6): `y e_i = ζ^{-i} e_i`. -/
def matY (ζ : K) : Matrix (ZMod p) (ZMod p) K := fun i j => if i = j then ζ⁻¹ ^ i.val else 0

/-- (5.6): `z e_i = ζ e_i`. -/
def matZ (ζ : K) : Matrix (ZMod p) (ZMod p) K := ζ • (1 : Matrix (ZMod p) (ZMod p) K)

/-- (5.6): `u e_i = e_{-i}`. -/
def matU : Matrix (ZMod p) (ZMod p) K := fun i j => if i = -j then 1 else 0

end Heisenberg

/-! ## §7.2 Strings of exponents -/

/-- §7.2: a string of type `ρ` and length `m + 1`, encoded as the pair `(ρ, m)`, has real exponents
`-m/2, -m/2 + 1, …, m/2`; we record the doubled exponents `-m, -m + 2, …, m` with the type. -/
def stringSupport {α : Type*} (s : α × ℕ) : Multiset (α × ℤ) :=
  (Multiset.range (s.2 + 1)).map (fun (k : ℕ) => (s.1, 2 * (k : ℤ) - s.2))

/-- §7.2: the support of a finite list of strings, as a multiset of (type, doubled exponent). -/
def support {α : Type*} (S : Multiset (α × ℕ)) : Multiset (α × ℤ) :=
  S.bind stringSupport

end StrongTateHK
