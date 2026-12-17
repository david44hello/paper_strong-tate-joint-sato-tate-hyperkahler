-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Pi

public section
open Matrix

namespace StrongTateHK

/- Kill all unwanted coordinates with successive factors of the diagonal operator
minus one of its eigenvalues. Each factor is nonzero at the chosen coordinate. -/
private theorem isolateCoordinate {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (W : Submodule K (ι → K)) (d : ι → K) (hd : Function.Injective d)
    (hy : ∀ v ∈ W, (fun j => d j * v j) ∈ W) (i : ι)
    (hi : ∃ v ∈ W, v i ≠ 0) : Pi.single i (1 : K) ∈ W := by
  have step (S : Finset ι) (hS : i ∉ S) :
      ∃ v ∈ W, v i ≠ 0 ∧ ∀ j ∈ S, v j = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨v,hv,hvi⟩ := hi
      exact ⟨v,hv,hvi,by simp⟩
    | @insert j S _ ih =>
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨v,hv,hvi,hzero⟩ := ih hS.2
      refine ⟨_, W.sub_mem (hy v hv) (W.smul_mem (d j) hv), ?_, ?_⟩
      · change d i * v i - d j * v i ≠ 0
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (hd.ne hS.1)) hvi
      · intro l hl
        change d l * v l - d j * v l = 0
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact sub_self _
        · simp [hzero l hl]
  obtain ⟨v,hv,hvi,hzero⟩ := step (Finset.univ.erase i) (by simp)
  have hone : (v i)⁻¹ • v = Pi.single i (1 : K) := by
    ext j
    by_cases h : j = i
    · subst j; simp [hvi]
    · simp [h, hzero j (by simp [h])]
  exact hone ▸ W.smul_mem (v i)⁻¹ hv

/-- The shift and diagonal matrices of (5.6) have no common proper nonzero
invariant subspace, even without the primality and oddness restrictions on p. -/
theorem formula_5_6_irreducible_proof {K : Type*} [Field K] (p : ℕ) [NeZero p] (ζ : K)
    (hζ : IsPrimitiveRoot ζ p) (W : Submodule K (ZMod p → K))
    (hx : ∀ v ∈ W, matX p *ᵥ v ∈ W) (hy : ∀ v ∈ W, matY p ζ *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hv0 (funext hall)
  let d : ZMod p → K := fun j => ζ⁻¹ ^ j.val
  have hd : Function.Injective d := by
    intro j l heq
    have hval := hζ.inv.pow_inj (ZMod.val_lt j) (ZMod.val_lt l) heq
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) hval
  have hy' (w : ZMod p → K) (hw : w ∈ W) : (fun j => d j * w j) ∈ W := by
    have he : matY p ζ *ᵥ w = fun j => d j * w j := by
      funext j
      simp [mulVec_apply_eq_sum, matY, d, ite_mul]
    rw [← he]
    exact hy w hw
  have hs := isolateCoordinate W d hd hy' i ⟨v,hv,hi⟩
  have translate (n : ℕ) : Pi.single (i + n : ZMod p) (1 : K) ∈ W := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      have he : matX p *ᵥ Pi.single (i + n) (1 : K) =
          Pi.single (i + (↑(n+1) : ZMod p)) 1 := by
        rw [mulVec_single_one]
        ext j
        simp [matX, Pi.single_apply, add_assoc]
      rw [← he]
      exact hx _ ih
  have all (j : ZMod p) : Pi.single j (1 : K) ∈ W := by
    simpa using translate (j-i).val
  apply top_unique
  intro w _
  rw [← Finset.univ_sum_single w]
  apply W.sum_mem
  intro j _
  convert W.smul_mem (w j) (all j) using 1
  ext l
  by_cases hl : l = j <;> simp [hl]

end StrongTateHK
