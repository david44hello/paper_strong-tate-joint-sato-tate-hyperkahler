-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Ring.GeomSum

public section

namespace StrongTateHK

/- The geometric sum contributes one more factor of p at every step. This avoids
binomial coefficients and works even when the ambient ring is not commutative. -/
private theorem powerStep {R : Type*} [Ring R] (p : ℕ) (x : R)
    (h : ∃ y, x - 1 = p • y) (r : ℕ) :
    ∃ z, x ^ (p^r) - 1 = p^(r+1) • z := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    let a := x ^ (p^r)
    obtain ⟨z, hz⟩ := ih
    change a - 1 = p^(r+1) • z at hz
    have hdiv : ∃ b, a - 1 = p • b := by
      refine ⟨p^r • z, ?_⟩
      rw [hz, pow_succ', mul_smul]
    obtain ⟨b,hb⟩ := hdiv
    have hs : (∑ i ∈ Finset.range p, a^i) =
        p • ((∑ i ∈ Finset.range p, b * ∑ j ∈ Finset.range i, a^j) + 1) := by
      have each (i : ℕ) : a^i - 1 = p • (b * ∑ j ∈ Finset.range i, a^j) := by
        rw [← mul_geom_sum, hb, smul_mul_assoc]
      rw [smul_add, Finset.smul_sum]
      simp_rw [← each, Finset.sum_sub_distrib]
      simp
    refine ⟨z * ((∑ i ∈ Finset.range p, b * ∑ j ∈ Finset.range i, a^j) + 1), ?_⟩
    rw [pow_succ p r, pow_mul, ← mul_geom_sum a p, hz, hs, smul_mul_assoc,
      mul_smul_comm, ← mul_smul, pow_succ p (r+1)]

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- A matrix reducing to the identity modulo p has exponent dividing p^k
over the ring modulo p^(k+1). -/
theorem congruenceExponent (p k : ℕ) [NeZero p]
    (x : Matrix n n (ZMod (p^(k+1))))
    (h : (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)).mapMatrix x = 1) :
    x ^ (p^k) = 1 := by
  let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  have hf : f.mapMatrix (x - 1) = 0 := by rw [map_sub, map_one, h, sub_self]
  have hd (i j : n) : p ∣ ((x - 1) i j).val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply
      (h := dvd_pow_self p (Nat.succ_ne_zero k))]
    exact congrArg (fun M : Matrix n n (ZMod p) => M i j) hf
  choose w hw using hd
  let y : Matrix n n (ZMod (p^(k+1))) := fun i j => w i j
  have hy : x - 1 = p • y := by
    ext i j
    rw [Matrix.smul_apply, nsmul_eq_mul]
    exact (ZMod.natCast_zmod_val _).symm.trans <| by rw [hw, Nat.cast_mul]
  obtain ⟨z,hz⟩ := powerStep p x ⟨y,hy⟩ k
  apply sub_eq_zero.mp
  rw [hz]
  ext i j
  rw [Matrix.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Matrix.zero_apply]

open Matrix

theorem sec6_4_congruence_kernel_proof (p : ℕ) [Fact p.Prime] (k : ℕ) (n : Type*) [Fintype n]
    [DecidableEq n] :
    IsPGroup p (GeneralLinearGroup.map (n := n)
      (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p))).ker := by
  intro x
  refine ⟨k, Subtype.ext (Units.ext ?_)⟩
  change ↑(x.val ^ (p^k)) = (1 : Matrix n n (ZMod (p^(k+1))))
  rw [Units.val_pow_eq_pow_val]
  apply congruenceExponent
  exact congrArg Units.val (MonoidHom.mem_ker.mp x.property)

end StrongTateHK
