-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

public section
open Matrix

namespace StrongTateHK

section Matrices

variable {K : Type*} [Field K] {p : ℕ} [NeZero p]

private theorem rightX (M : Matrix (ZMod p) (ZMod p) K) (i j : ZMod p) :
    (M * matX (K := K) p) i j = M i (j + 1) := by
  simp [Matrix.mul_apply, matX, mul_ite]

private theorem rightU (M : Matrix (ZMod p) (ZMod p) K) (i j : ZMod p) :
    (M * matU (K := K) p) i j = M i (-j) := by
  simp [Matrix.mul_apply, matU, mul_ite]

private theorem rightY (M : Matrix (ZMod p) (ZMod p) K) (ζ : K) (i j : ZMod p) :
    (M * matY p ζ) i j = M i j * ζ⁻¹ ^ j.val := by
  simp [Matrix.mul_apply, matY, mul_ite]

private theorem powersX (r : ℕ) (i j : ZMod p) :
    (matX (K := K) p ^ r) i j = if i = j + r then 1 else 0 := by
  induction r generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ, rightX, ih, Nat.cast_succ, add_assoc, add_comm (1 : ZMod p)]

private theorem powersY (ζ : K) (r : ℕ) (i j : ZMod p) :
    (matY p ζ ^ r) i j = if i = j then (ζ⁻¹ ^ j.val)^r else 0 := by
  induction r with
  | zero => simp [Matrix.one_apply]
  | succ r ih => rw [pow_succ, rightY, ih, ite_mul, zero_mul, pow_succ]

omit [NeZero p] in
private theorem periodicPower {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : ℕ}
    (h : (a : ZMod p) = (b : ZMod p)) : ζ⁻¹ ^ a = ζ⁻¹ ^ b := by
  have hmod (n : ℕ) : ζ⁻¹ ^ (n % p) = ζ⁻¹ ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hζ.inv.pow_eq_one, one_pow, mul_one]
  rw [← hmod a, ← hmod b, (ZMod.natCast_eq_natCast_iff' a b p).mp h]

private theorem inversionTrace (p : ℕ) [NeZero p] (hp : Odd p) :
    trace (matU (K := K) p) = 1 := by
  have fixed (i : ZMod p) (hi : i = -i) : i = 0 := by
    obtain ⟨r,hr⟩ := hp
    have htwo : (2 : ZMod p) * i = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hi
    have he : (2 : ZMod p) * r + 1 = 0 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) hr.symm
    calc
      i = (2 * (r : ZMod p) + 1) * i - r * (2 * i) := by ring
      _ = 0 := by rw [he,htwo]; simp
  rw [Matrix.trace, Finset.sum_eq_single 0]
  · simp [diag, matU]
  · intro i _ hi
    exact ite_eq_right (fun hh => hi (fixed i hh))
  · simp

end Matrices

theorem formula_5_6_proof {K : Type*} [Field K] (p : ℕ) [NeZero p] (hp : Odd p) (ζ : K)
    (hζ : IsPrimitiveRoot ζ p) :
    matX (K := K) p ^ p = 1 ∧ matY p ζ ^ p = 1 ∧
    matX p * matY p ζ = matZ p ζ * matY p ζ * matX p ∧
    (∀ g : Matrix (ZMod p) (ZMod p) K, g * matZ p ζ = matZ p ζ * g) ∧
    matU (K := K) p * matU p = 1 ∧ matU p * matX (K := K) p * matU p = matX p ^ (p - 1) ∧
    matU p * matY p ζ * matU p = matY p ζ ^ (p - 1) ∧
    trace (matU (K := K) p) = 1 ∧ trace (matZ p ζ * matU p) = ζ := by
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hc : ((p-1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub hp1]; simp
  have htr : trace (matU (K := K) p) = 1 := inversionTrace p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, htr, ?_⟩
  · ext i j
    simp [powersX, Matrix.one_apply]
  · ext i j
    rw [powersY, ← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow, Matrix.one_apply]
  · ext i j
    rw [rightY, matZ, Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.smul_apply,
      rightX, smul_eq_mul]
    by_cases h : i = j+1
    · subst i
      have hv : ζ⁻¹ ^ (j+1).val = ζ⁻¹ ^ (j.val+1) :=
        periodicPower hζ (by simp)
      simp [matX, matY, hv, pow_succ, mul_left_comm ζ, hζ.ne_zero (NeZero.ne p)]
    · simp [matX, matY, h]
  · intro g
    simp [matZ]
  · ext i j
    rw [rightU, Matrix.one_apply]
    simp [matU]
  · ext i j
    rw [rightU, rightX, powersX, hc]
    simp [matU, neg_add_rev, add_comm]
  · ext i j
    rw [rightU, rightY, powersY]
    by_cases h : i = j
    · subst i
      simp only [matU, neg_neg, ite_eq_left, one_mul, ← pow_mul]
      exact periodicPower hζ (by rw [Nat.cast_mul, hc]; simp)
    · simp [matU, h]
  · rw [matZ, Matrix.smul_mul, one_mul, trace_smul, htr, smul_eq_mul, mul_one]

end StrongTateHK
