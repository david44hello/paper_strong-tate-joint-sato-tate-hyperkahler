-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

public section
open Module

namespace StrongTateHK

/- Two lifts of a projective operator have the same conjugation action on
projections, since the kernel acts by scalars. -/
private theorem sameConjugate {k V G Q : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Group G] [Group Q] (ρ : Representation k G V) (π : G →* Q)
    (hπ : ∀ g ∈ π.ker, ∃ c : k, ∀ x : V, ρ g x = c • x)
    (P : End k V) {g h : G} (he : π g = π h) (x : V) :
    ρ g (P (ρ g⁻¹ x)) = ρ h (P (ρ h⁻¹ x)) := by
  obtain ⟨c,hc⟩ := hπ (h⁻¹*g) (by simp [MonoidHom.mem_ker, he])
  have comm (y : V) : ρ (h⁻¹*g) (P y) = P (ρ (h⁻¹*g) y) := by
    rw [hc, hc, map_smul]
  apply (ρ.apply_bijective h⁻¹).1
  rw [← End.mul_apply, ← map_mul, comm, ρ.inv_self_apply,
    map_mul, End.mul_apply, ρ.self_inv_apply]

/-- Averaging over the projective image splits every subrepresentation.
The linear image itself may be infinite, as may the vector space. -/
theorem semisimple_of_finite_projective_proof {k V G Q : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Group G] [Group Q] [Finite Q]
    (ρ : Representation k G V) (π : G →* Q)
    (hπ : ∀ g ∈ π.ker, ∃ c : k, ∀ x : V, ρ g x = c • x) :
    ρ.IsSemisimpleRepresentation := by
  classical
  constructor
  intro W
  obtain ⟨B,hB⟩ := W.toSubmodule.exists_isCompl
  let P := W.toSubmodule.projection B hB
  let := Fintype.ofFinite π.range
  choose s hs using π.rangeRestrict_surjective
  let f (g : G) : End k V := ρ g * P * ρ g⁻¹
  let r : k := Fintype.card π.range
  have hr : r ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let A : End k V := r⁻¹ • ∑ i, f (s i)
  have applyA (x : V) : A x = r⁻¹ • ∑ i, f (s i) x := by
    simp [A, LinearMap.sum_apply]
  have mem (x : V) : A x ∈ W.toSubmodule := by
    rw [applyA]
    refine W.toSubmodule.smul_mem _ (W.toSubmodule.sum_mem fun i _ => ?_)
    exact W.apply_mem_toSubmodule _ (Submodule.projection_apply_mem hB _)
  have fix (x : V) (hx : x ∈ W.toSubmodule) : A x = x := by
    have hfix (g : G) : f g x = x := by
      change ρ g (P (ρ g⁻¹ x)) = x
      rw [show P (ρ g⁻¹ x) = ρ g⁻¹ x from
        Submodule.projection_apply_of_mem_left hB (W.apply_mem_toSubmodule _ hx)]
      exact ρ.self_inv_apply g x
    rw [applyA]
    simp_rw [hfix]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ hr x
  have comm (g : G) (x : V) : A (ρ g x) = ρ g (A x) := by
    rw [applyA, applyA, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict g))
      (fun i => f (s i) (ρ g x))]
    apply Finset.sum_congr rfl
    intro i _
    have same : π (s (π.rangeRestrict g * i)) = π (g * s i) := by
      change (π.rangeRestrict (s _) : Q) = (π.rangeRestrict (g * s i) : Q)
      rw [hs, map_mul, hs]
    change f (s (π.rangeRestrict g * i)) (ρ g x) = ρ g (f (s i) x)
    refine (sameConjugate ρ π hπ P same (ρ g x)).trans ?_
    rw [mul_inv_rev, map_mul, map_mul, End.mul_apply, End.mul_apply, ρ.inv_self_apply]
    rfl
  let U : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker A
    apply_mem_toSubmodule := by
      intro g x hx
      exact LinearMap.mem_ker.mpr (by rw [comm, LinearMap.mem_ker.mp hx, map_zero]) }
  refine ⟨U, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor <;> apply Subrepresentation.toSubmodule_injective
  · apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot k).mpr ((fix x hx.1).symm.trans (LinearMap.mem_ker.mp hx.2))
  · apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨A x, mem x, x - A x,
      LinearMap.mem_ker.mpr (by rw [map_sub, fix _ (mem x), sub_self]), add_sub_cancel _ _⟩

end StrongTateHK
