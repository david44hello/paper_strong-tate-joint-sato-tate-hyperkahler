-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section
open Matrix
namespace StrongTateHK

section Return
variable {n : ℕ}

private abbrev PairIndex (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}
private abbrev Slots (n : ℕ) := Fin n ⊕ (Fin 2 × PairIndex n)

/- Group the ordered pairs by orbits of the swap. -/
private def orbitIndex : Slots n → Fin n × Fin n
  | .inl i => (i,i)
  | .inr (a,p) => if a = 0 then p.val else p.val.swap

private def unpack (p : Fin n × Fin n) : Slots n :=
  if h : p.1 < p.2 then .inr (0, ⟨p,h⟩)
  else if h' : p.2 < p.1 then .inr (1, ⟨p.swap,h'⟩)
  else .inl p.1

private def orderPairs (n : ℕ) : Slots n ≃ (Fin n × Fin n) where
  toFun := orbitIndex
  invFun := unpack
  left_inv := by
    rintro (i | ⟨b, ⟨⟨i,j⟩,h⟩⟩)
    · simp [unpack, orbitIndex]
    · change i < j at h
      fin_cases b <;> simp [orbitIndex, unpack, h, h.not_gt]
  right_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [unpack, orbitIndex, h]
    · simp [unpack, orbitIndex]
    · simp [unpack, orbitIndex, h, h.not_gt]

private def flipSlot : Slots n → Slots n
  | .inl i => .inl i
  | .inr (a,p) => .inr (if a = 0 then 1 else 0, p)

private theorem flipIndex (b : Slots n) :
    (orderPairs n b).swap = orderPairs n (flipSlot b) := by
  rcases b with i | ⟨a,p⟩
  · rfl
  · fin_cases a <;> rfl

variable {R : Type*} [CommRing R]

private def swapBlock (x : Fin n → R) (t : R) (p : PairIndex n) : Matrix (Fin 2) (Fin 2) R :=
  !![1, -(t * x p.val.1); -(t * x p.val.2), 1]

private theorem grouped (x : Fin n → R) (t : R)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (hT : ∀ a b, T a b = if a = b.swap then x b.2 else 0) :
    reindex (orderPairs n).symm (orderPairs n).symm (1 - t • T) =
      fromBlocks (diagonal (fun i => 1 - x i * t)) 0 0 (blockDiagonal (swapBlock x t)) := by
  ext a b
  change (1 - t • T) (orderPairs n a) (orderPairs n b) = _
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hT, flipIndex]
  simp only [(orderPairs n).injective.eq_iff]
  rcases a with i | ⟨i,p⟩ <;> rcases b with j | ⟨j,q⟩
  · by_cases h : i = j <;> simp [flipSlot, orderPairs, orbitIndex, h, mul_comm]
  · simp [flipSlot]
  · simp [flipSlot]
  · rw [fromBlocks_apply₂₂, blockDiagonal_apply']
    by_cases h : p = q
    · subst q
      fin_cases i <;> fin_cases j <;> simp [flipSlot, swapBlock, orderPairs, orbitIndex]
    · simp [flipSlot, h]

end Return

/-- For a diagonal return operator with entries x, the tensor swap sends
the basis vector indexed by (i,j) to xⱼ times the vector indexed by (j,i). -/
theorem sec7_5_swap_det_proof {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (t : R)
    (T : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (hT : ∀ a b, T a b = if a = b.swap then x b.2 else 0) :
    T ^ 2 = diagonal (fun a => x a.1 * x a.2) ∧
    (1 - t • T).det = (∏ i, (1 - x i * t)) *
      ∏ b : {a : Fin n × Fin n // a.1 < a.2}, (1 - x b.val.1 * x b.val.2 * t^2) := by
  constructor
  · ext a b
    rw [pow_two, mul_apply, Finset.sum_eq_single b.swap]
    · rw [hT, hT, Prod.swap_swap, diagonal_apply]
      by_cases h : a = b
      · subst a; simp
      · simp [h]
    · intro c _ hc
      rw [hT c b, ite_eq_right hc, mul_zero]
    · simp
  · rw [← det_reindex_self (orderPairs n).symm, grouped x t T hT, det_fromBlocks_zero₂₁,
      det_diagonal, det_blockDiagonal]
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    rw [swapBlock, det_fin_two_of]
    ring

end StrongTateHK
