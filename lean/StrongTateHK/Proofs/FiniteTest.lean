-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Matrix.Basis

/-!
# Proofs: the finite test of §5.1 and small group facts of §§2.3, 5.3, 6.4

Proofs of the rows `sec5_1_subgroup`, `sec5_1_prod`, `sec5_1_elementary_nilpotent`,
`sec5_1_elementary_map`, `sec5_1_sufficient`, `sec5_3_central_nilpotent`, `sec5_3_subnormal`,
`sec6_4_central_cyclic` and `sec2_3_commutant_scalar` of `StrongTateHK.Paper.Statements`.
-/

public section

open Matrix

namespace StrongTateHK

/-- If `N` is the kernel of a homomorphism into a nilpotent group, then `A ⧸ N` is nilpotent
(it is isomorphic to the range, a subgroup of a nilpotent group). -/
private theorem ftest_nilpotent_quot_of_eq_ker {A B : Type*} [Group A] [Group B]
    [Group.IsNilpotent B] (f : A →* B) (N : Subgroup A) [N.Normal] (hN : N = f.ker) :
    Group.IsNilpotent (A ⧸ N) := by
  subst hN
  exact (Group.isNilpotent_congr (QuotientGroup.quotientKerEquivRange f)).mpr inferInstance

/-! ## §5.1 The finite test -/

/-- §5.1: having an abelian normal subgroup with nilpotent quotient passes to subgroups. -/
theorem sec5_1_subgroup_proof {G : Type*} [Group G] (H : Subgroup G) (h : AbelianByNilpotent G) :
    AbelianByNilpotent H := by
  obtain ⟨U, hUn, hUab, hUnil⟩ := h
  have := hUn
  have := hUnil
  have hUH : (U.subgroupOf H).Normal := hUn.subgroupOf H
  refine ⟨U.subgroupOf H, hUH, ?_, ?_⟩
  · intro a ha b hb
    exact Subtype.ext (hUab _ ha _ hb)
  · refine ftest_nilpotent_quot_of_eq_ker ((QuotientGroup.mk' U).comp H.subtype) _ ?_
    ext x
    simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]

/-- §5.1: having an abelian normal subgroup with nilpotent quotient passes to products. -/
theorem sec5_1_prod_proof {G₁ G₂ : Type*} [Group G₁] [Group G₂] (h₁ : AbelianByNilpotent G₁)
    (h₂ : AbelianByNilpotent G₂) : AbelianByNilpotent (G₁ × G₂) := by
  obtain ⟨U₁, hU₁, hab₁, hnil₁⟩ := h₁
  obtain ⟨U₂, hU₂, hab₂, hnil₂⟩ := h₂
  have := hU₁
  have := hU₂
  have := hnil₁
  have := hnil₂
  refine ⟨U₁.prod U₂, inferInstance, ?_, ?_⟩
  · intro a ha b hb
    rw [Subgroup.mem_prod] at ha hb
    exact Prod.ext (hab₁ _ ha.1 _ hb.1) (hab₂ _ ha.2 _ hb.2)
  · refine ftest_nilpotent_quot_of_eq_ker
      ((QuotientGroup.mk' U₁).prodMap (QuotientGroup.mk' U₂)) _ ?_
    rw [MonoidHom.ker_prodMap, QuotientGroup.ker_mk', QuotientGroup.ker_mk']

/-- §5.1: a finite elementary group (a `p`-group times a cyclic group of order prime to `p`) is
nilpotent: it is the image of the nilpotent group `P × C` under multiplication. -/
theorem sec5_1_elementary_nilpotent_proof {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (h : IsElementary p G) : Group.IsNilpotent G := by
  obtain ⟨P, C, hP, hC, -, hcomm, hsup⟩ := h
  have : Group.IsNilpotent P := hP.isNilpotent
  have := hC
  let φ : P × C →* G :=
    MonoidHom.noncommCoprod P.subtype C.subtype (fun a b => hcomm a a.2 b b.2)
  have hφ : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hsup]
    refine sup_le (fun x hx => ⟨(⟨x, hx⟩, 1), ?_⟩) (fun x hx => ⟨(1, ⟨x, hx⟩), ?_⟩)
    · exact mul_one x
    · exact one_mul x
  exact Group.nilpotent_of_surjective φ hφ

/-- §5.1: the image of a finite elementary group is elementary. -/
theorem sec5_1_elementary_map_proof {G H : Type*} [Group G] [Group H] [Finite G] {p : ℕ}
    [Fact p.Prime] (f : G →* H) (hf : Function.Surjective f) (h : IsElementary p G) :
    IsElementary p H := by
  obtain ⟨P, C, hP, hC, hcop, hcomm, hsup⟩ := h
  have := hC
  refine ⟨P.map f, C.map f, hP.map f, ?_, ?_, ?_, ?_⟩
  · exact isCyclic_of_surjective (f.subgroupMap C) (f.subgroupMap_surjective C)
  · exact Nat.Coprime.coprime_dvd_left (Subgroup.card_map_dvd C f) hcop
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
    rw [← map_mul, ← map_mul, hcomm a ha b hb]
  · rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective f hf]

set_option linter.unusedVariables false in
/-- §5.1, the sufficient condition: `J ⧸ (N_R ∩ N_P)` embeds in `(J ⧸ N_R) × (G ⧸ N_P)`.
(The hypothesis `hJ : NR ≤ J` of the statement is not needed.) -/
theorem sec5_1_sufficient_proof {G : Type*} [Group G] (NR NP : Subgroup G) [NR.Normal]
    [NP.Normal] (hP : Group.IsNilpotent (G ⧸ NP))
    (hab : ∀ a ∈ NR ⊓ NP, ∀ b ∈ NR ⊓ NP, a * b = b * a)
    (J : Subgroup G) (hJ : NR ≤ J) (hJnil : Group.IsNilpotent (J ⧸ NR.subgroupOf J)) :
    AbelianByNilpotent J := by
  have := hP
  have := hJnil
  have hn : ((NR ⊓ NP).subgroupOf J).Normal := Subgroup.Normal.subgroupOf inferInstance J
  refine ⟨(NR ⊓ NP).subgroupOf J, hn, ?_, ?_⟩
  · intro a ha b hb
    exact Subtype.ext (hab _ ha _ hb)
  · refine ftest_nilpotent_quot_of_eq_ker
      ((QuotientGroup.mk' (NR.subgroupOf J)).prod ((QuotientGroup.mk' NP).comp J.subtype)) _ ?_
    ext x
    simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]

/-! ## §§5.3 and 6.4 Small group facts -/

/-- §5.3: a central extension of a nilpotent group is nilpotent. -/
theorem sec5_3_central_nilpotent_proof {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (h : Group.IsNilpotent (G ⧸ Z)) : Group.IsNilpotent G := by
  have := h
  exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' Z)
    (by rwa [QuotientGroup.ker_mk'])

/-- §5.3: every subgroup of a finite nilpotent group is subnormal (normalizer condition plus
descending induction on the finite lattice of subgroups). -/
theorem sec5_3_subnormal_proof {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G) : H.IsSubnormal := by
  have hnc : NormalizerCondition G := Group.normalizerCondition_of_isNilpotent
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  refine WellFoundedGT.induction H ?_
  intro K ih
  rcases eq_or_ne K ⊤ with rfl | hne
  · exact Subgroup.IsSubnormal.top
  · have hlt : K < Subgroup.normalizer K := hnc K (lt_top_iff_ne_top.mpr hne)
    exact Subgroup.IsSubnormal.step K _ hlt.le (ih _ hlt) Subgroup.normal_in_normalizer

/-- §6.4: a central extension of a cyclic group is abelian. -/
theorem sec6_4_central_cyclic_proof {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (h : IsCyclic (G ⧸ Z)) : ∀ a b : G, a * b = b * a := by
  have := h
  have hcomm := (QuotientGroup.mk' Z).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rwa [QuotientGroup.ker_mk'])
  exact fun a b => hcomm.is_comm.comm a b

/-! ## §2.3 Scalars -/

/-- §2.3: an operator commuting with the full matrix algebra is a scalar. -/
theorem sec2_3_commutant_scalar_proof {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (h : ∀ B : Matrix n n K, A * B = B * A) : ∃ c : K, A = scalar n c := by
  obtain ⟨c, hc⟩ :=
    Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => (h (single i j 1)).symm)
  exact ⟨c, hc.symm⟩

end StrongTateHK
