-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Trace
import StrongTateHK.Proofs.Algebra
import StrongTateHK.Proofs.Matrices

public section

open Matrix
namespace StrongTateHK

/-- In the character formula for induction, f extends a linear character by zero.
The trace in (5.6) is outside even the scalar span of these induced characters
from subnormal subgroups. Only the two matrix values at z and u are needed. -/
theorem sec5_4_virtual_obstruction_proof {K G : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    {p : ℕ} [NeZero p] (hp : Odd p) (hp1 : 1 < p) {x y z u : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z = x * y * x⁻¹ * y⁻¹)
    (hzc : ∀ g : G, g * z = z * g) (hux : u * x * u⁻¹ = x⁻¹) (huy : u * y * u⁻¹ = y⁻¹)
    (hgen : Subgroup.closure {x, y, u} = ⊤) (ζ : K) (hζ : IsPrimitiveRoot ζ p)
    (T : G →* Matrix (ZMod p) (ZMod p) K) (hzT : T z = matZ p ζ) (huT : T u = matU p) :
    (fun g => trace (T g)) ∉ Submodule.span K {φ : G → K |
      ∃ (H : Subgroup G) (χ : H →* Kˣ) (f : G → K), H.IsSubnormal ∧
        (∀ h : H, f h.val = (χ h : K)) ∧ (∀ g ∉ H, f g = 0) ∧
        ∀ a, φ a = (Nat.card H : K)⁻¹ * ∑ g : G, f (g * a * g⁻¹)} := by
  intro hspan
  have htr : trace (T (z*u)) = trace (T u) := by
    refine Submodule.span_induction (p := fun ψ _ => ψ (z*u) = ψ u) ?_ rfl ?_ ?_ hspan
    · rintro φ ⟨H,χ,f,hH,hf,h0,hφ⟩
      rw [hφ, hφ]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      by_cases ht : H = ⊤
      · subst H
        let ι : G →* (⊤ : Subgroup G) :=
          { toFun := fun a => ⟨a,Subgroup.mem_top _⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        have hcomp (a : G) : f a = ((χ.comp ι) a : K) := hf (ι a)
        have hc : (χ.comp ι) (z*u) = (χ.comp ι) u := by
          rw [hz]
          exact sec5_4_linear_character_proof _ x y u
        rw [hcomp, hcomp, map_mul, map_mul _ g (z*u), hc, map_mul _ (g*u), map_mul _ g u]
      · have hout : ¬ (g * u * g⁻¹ ∈ H ∨ g * (z*u) * g⁻¹ ∈ H) :=
          fun h => ht (sec5_4_subnormal_proof hp hx hy hz hzc hux huy hgen H hH ⟨g,h⟩)
        rw [h0 _ (not_or.mp hout).2, h0 _ (not_or.mp hout).1]
    · intro f g _ _ hf hg
      simp only [Pi.add_apply, hf, hg]
    · intro a f _ hf
      simp only [Pi.smul_apply, hf]
  obtain ⟨_,_,_,_,_,_,_,ht,htz⟩ := formula_5_6_proof p hp ζ hζ
  rw [map_mul, hzT, huT, htz, ht] at htr
  exact hζ.ne_one hp1 htr

end StrongTateHK
