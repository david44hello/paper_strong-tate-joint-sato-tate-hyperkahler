-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

open Matrix

namespace StrongTateHK

private theorem firstColumn (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (x y v : Fin 2 → ℚ) (h : (x,y) ∈ W) :
    (x 0 • v, y 0 • v) ∈ W := by
  have haxis : (![x 0, 0], ![y 0, 0]) ∈ W := by
    convert W.smul_mem (1/2 : ℚ) (W.add_mem h (hF x y h)) using 1
    ext i <;> fin_cases i <;> simp [reflection, vecHead, vecTail] <;> ring
  convert W.add_mem (W.smul_mem (v 0) haxis) (W.smul_mem (v 1) (hJ _ _ haxis)) using 1
  ext i <;> fin_cases i <;> simp [quarterTurn, vecHead, vecTail] <;> ring

private theorem bothColumns (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (x y v : Fin 2 → ℚ) (h : (x,y) ∈ W) (i : Fin 2) :
    (x i • v, y i • v) ∈ W := by
  fin_cases i
  · exact firstColumn W hJ hF x y v h
  · simpa [quarterTurn, mulVec_apply_eq_sum, Fin.sum_univ_two] using
      firstColumn W hJ hF _ _ (-v) (hJ x y h)

/-- For a pair of nonproportional vectors the joint orbit spans both planes. -/
theorem sec4_3_pair_proof (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (x y : Fin 2 → ℚ) (hxy : (x,y) ∈ W) (hne : x 0 * y 1 ≠ x 1 * y 0) :
    W = ⊤ := by
  let D := x 0 * y 1 - x 1 * y 0
  have hD : D ≠ 0 := sub_ne_zero.mpr hne
  apply top_unique
  rintro ⟨v,w⟩ _
  let a := D⁻¹ • (y 1 • v - x 1 • w)
  let b := D⁻¹ • (x 0 • w - y 0 • v)
  convert W.add_mem (bothColumns W hJ hF x y a hxy 0)
    (bothColumns W hJ hF x y b hxy 1) using 1
  ext i <;> simp [a,b] <;> field_simp <;> unfold D <;> ring

/-- A subdirect invariant subspace is either full or a scalar graph. -/
theorem sec4_3_subdirect_proof (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (h₁ : ∀ x, ∃ y, (x,y) ∈ W) (h₂ : ∀ y, ∃ x, (x,y) ∈ W) :
    W = ⊤ ∨ ∃ c : ℚ, c ≠ 0 ∧ ∀ x y, (x,y) ∈ W ↔ y = c • x := by
  by_cases htop : W = ⊤
  · exact Or.inl htop
  right
  obtain ⟨z,hz⟩ := h₁ ![1,0]
  let c := z 0
  have graph (v : Fin 2 → ℚ) : (v,c • v) ∈ W := by
    simpa [c] using firstColumn W hJ hF _ _ v hz
  have vert (u : Fin 2 → ℚ) (hu : (0,u) ∈ W) : u = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hzero
      exact hn (funext hzero)
    have hy : (0, ![0,1]) ∈ W := by
      have hh := bothColumns W hJ hF 0 u ((u i)⁻¹ • ![0,1]) hu i
      rw [smul_inv_smul₀ hi] at hh
      simpa using hh
    apply htop
    apply sec4_3_pair_proof W hJ hF _ _ (W.add_mem (graph ![1,0]) hy)
    simp
  have uniq (x y : Fin 2 → ℚ) (h : (x,y) ∈ W) : y = c • x := by
    exact sub_eq_zero.mp (vert _ (by simpa using W.sub_mem h (graph x)))
  refine ⟨c, ?_, fun x y => ⟨uniq x y, fun he => he.symm ▸ graph x⟩⟩
  obtain ⟨w,hw⟩ := h₂ ![1,0]
  intro hc
  have e := congrFun (uniq _ _ hw) 0
  simp [hc] at e

/-- The two diagonal lines, the two coordinate axes, and each diagonal-axis
pair meet the nonproportionality criterion. -/
theorem sec4_3_hodge_lines_proof (W : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hJ : ∀ x y, (x,y) ∈ W → (quarterTurn *ᵥ x, quarterTurn *ᵥ y) ∈ W)
    (hF : ∀ x y, (x,y) ∈ W → (reflection *ᵥ x, reflection *ᵥ y) ∈ W)
    (h : (![1,1], ![1,-1]) ∈ W ∨ (![1,0], ![0,1]) ∈ W ∨
      ∃ a : ℚ, (a = 1 ∨ a = -1) ∧ ((![1,a], ![1,0]) ∈ W ∨ (![1,a], ![0,1]) ∈ W)) :
    W = ⊤ := by
  rcases h with ha | hb | ⟨a,ha,hb⟩
  · exact sec4_3_pair_proof W hJ hF _ _ ha (by norm_num)
  · exact sec4_3_pair_proof W hJ hF _ _ hb (by norm_num)
  · rcases ha with rfl | rfl <;> rcases hb with hh | hh <;>
      exact sec4_3_pair_proof W hJ hF _ _ hh (by norm_num)

end StrongTateHK
