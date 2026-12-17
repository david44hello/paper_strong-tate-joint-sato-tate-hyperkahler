-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import StrongTateHK.Proofs.Algebra

public section
namespace StrongTateHK

private def padThree {K : Type*} [Field K] {n : ℕ} :
    (Fin n → K) →ₗ[K] (Fin 3 → K) where
  toFun v i := if h : i.val < n then v ⟨i.val,h⟩ else 0
  map_add' := by
    intro v w
    funext i
    split_ifs <;> simp [*]
  map_smul' := by
    intro c v
    funext i
    split_ifs <;> simp [*]

private theorem padCast {K : Type*} [Field K] {n : ℕ} (hn : n ≤ 3) (v : Fin n → K)
    (i : Fin n) : padThree v (Fin.castLE hn i) = v i := by
  simp [padThree, i.isLt]

/-- Diagonalization followed by the hyperbolic construction works for an
arbitrary quadratic space of dimension at most three, including singular forms. -/
theorem sec2_1_quadratic_embedding_proof {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (hd : Module.finrank K V ≤ 3)
    (Q : QuadraticForm K V) :
    ∃ f : V →ₗ[K] (Fin 3 → K × K), Function.Injective f ∧ ∀ v, hyp3 (f v) (f v) = Q v := by
  let := invertibleOfNonzero h2
  obtain ⟨w,⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨hi,ha,hs,hq⟩ := sec2_1_diagonal_embedding_proof h2 (padThree w)
  let D : (Fin 3 → K) →ₗ[K] (Fin 3 → K × K) :=
    { toFun := diagEmbed (padThree w), map_add' := ha, map_smul' := hs }
  refine ⟨D.comp (padThree.comp e.toLinearEquiv.toLinearMap), ?_, ?_⟩
  · intro v u he
    apply e.toLinearEquiv.injective
    funext i
    have h : padThree (e v) = padThree (e u) := hi he
    exact (padCast hd (e v) i).symm.trans ((congrFun h _).trans (padCast hd (e u) i))
  · intro v
    change hyp3 (diagEmbed (padThree w) (padThree (e v))) (diagEmbed _ (padThree (e v))) = Q v
    rw [hq, ← e.map_app v, QuadraticMap.weightedSumSquares_apply]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd)
    · intro i hi'
      have h : ¬ i.val < Module.finrank K V := fun hlt => hi' ⟨⟨i.val,hlt⟩,rfl⟩
      simp [padThree, h]
    · intro i
      simp only [padCast, smul_eq_mul, mul_assoc]

end StrongTateHK
