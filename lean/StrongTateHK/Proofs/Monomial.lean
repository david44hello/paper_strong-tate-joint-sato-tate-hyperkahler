-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

public section
open Module Submodule
open scoped commutatorElement

namespace StrongTateHK

section Blocks

variable {k V G Q : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Group G] [Group Q] (ρ : Representation k G V)

/- An independent orbit of subspaces can be recognized at the identity:
there is one subspace B containing all the other translates and disjoint from U. -/
private def Separated (U : Submodule k V) : Prop :=
  U ≠ ⊥ ∧ ∃ B : Submodule k V, Disjoint U B ∧
    ∀ g : G, U.map (ρ g) = U ∨ U.map (ρ g) ≤ B

private theorem composeMap (g h : G) (U : Submodule k V) :
    (U.map (ρ h)).map (ρ g) = U.map (ρ (g*h)) := by
  rw [← Submodule.map_comp, map_mul]
  rfl

private def blockStab (U : Submodule k V) : Subgroup G where
  carrier := {g | U.map (ρ g) = U}
  one_mem' := by
    change U.map (ρ 1) = U
    rw [map_one]
    exact Submodule.map_id _
  mul_mem' := by
    intro g h hg hh
    change U.map (ρ (g*h)) = U
    rw [← composeMap, show U.map (ρ h) = U from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change U.map (ρ g⁻¹) = U
    have h := composeMap ρ g⁻¹ g U
    rw [show U.map (ρ g) = U from hg, inv_mul_cancel, map_one] at h
    exact h.trans (Submodule.map_id _)

private theorem blockMem {g : G} {U : Submodule k V} (hg : g ∈ blockStab ρ U)
    {x : V} (hx : x ∈ U) : ρ g x ∈ U := by
  have hh : U.map (ρ g) = U := hg
  exact hh.le (Submodule.mem_map_of_mem hx)

private theorem disjointRefinement {U B : Submodule k V} (h : Disjoint U B)
    (f : End k V) (c : k) :
    Disjoint (U ⊓ f.eigenspace c) ((U ⊓ ⨆ d, ⨆ _ : d ≠ c, f.eigenspace d) ⊔ B) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx'
  have hzU : z ∈ U := by simpa using U.sub_mem hx.1 hy.1
  have hz0 := Submodule.disjoint_def.mp h _ hzU hz
  subst z
  rw [add_zero] at hx ⊢
  exact Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep c) _ hx.2 hy.2

variable [FiniteDimensional k V]

/- A scalar commutator with g implies that g sends each eigenspace into a
single eigenspace. If it is the same eigenvalue, dimension gives equality. -/
private theorem refineOrbit (U : Submodule k V) (hU : Separated ρ U)
    (s : G) (hs : s ∈ blockStab ρ U)
    (hcomm : ∀ g ∈ blockStab ρ U, ∃ d : k, ∀ x ∈ U, ρ ⁅s,g⁆ x = d • x)
    (c : k) (hne : U ⊓ End.eigenspace (ρ s) c ≠ ⊥) :
    Separated ρ (U ⊓ End.eigenspace (ρ s) c) := by
  obtain ⟨_, B, hd, hb⟩ := hU
  let E := U ⊓ End.eigenspace (ρ s) c
  refine ⟨hne, _, disjointRefinement hd (ρ s) c, fun g => ?_⟩
  rcases hb g with hg | hg
  · obtain ⟨d,hdg⟩ := hcomm g hg
    have he : E.map (ρ g) ≤ U ⊓ End.eigenspace (ρ s) (d*c) := by
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨blockMem ρ (U := U) (g := g) hg hx.1, End.mem_eigenspace_iff.mpr ?_⟩
      have key : ⁅s,g⁆ * (g*s) = s*g := by simp [commutatorElement_def, mul_assoc]
      have hgs := (blockStab ρ U).mul_mem (show g ∈ blockStab ρ U from hg) hs
      calc
        ρ s (ρ g x) = ρ (s*g) x := by rw [map_mul]; rfl
        _ = d • ρ (g*s) x := by
          rw [← key, map_mul ρ ⁅s,g⁆, End.mul_apply]
          exact hdg _ (blockMem ρ hgs hx.1)
        _ = (d*c) • ρ g x := by
          rw [map_mul, End.mul_apply, End.mem_eigenspace_iff.mp hx.2, map_smul, mul_smul]
    by_cases hdc : d*c = c
    · left
      rw [hdc] at he
      exact Submodule.eq_of_le_of_finrank_le he
        (E.equivMapOfInjective (ρ g) (ρ.apply_bijective g).1).finrank_eq.le
    · right
      refine he.trans (le_sup_of_le_left (inf_le_inf_left U ?_))
      exact le_iSup₂_of_le (d*c) hdc le_rfl
  · right
    exact (Submodule.map_mono inf_le_left).trans (hg.trans le_sup_right)

variable [IsAlgClosed k] [Group.IsNilpotent Q]

/- In a minimal such block the stabilizer acts by scalars: ascend the upper central
series of Q. At each step, an eigenspace in the block would otherwise refine it. -/
private theorem scalarOnMinimal (π : G →* Q)
    (hπ : ∀ g ∈ π.ker, ∃ c : k, ∀ x : V, ρ g x = c • x)
    (U : Submodule k V) (hU : Separated ρ U)
    (hmin : ∀ E, Separated ρ E → ¬ E < U) :
    ∀ g ∈ blockStab ρ U, ∃ c : k, ∀ x ∈ U, ρ g x = c • x := by
  have step (n : ℕ) : ∀ g ∈ blockStab ρ U, π g ∈ Subgroup.upperCentralSeries Q n →
      ∃ c : k, ∀ x ∈ U, ρ g x = c • x := by
    induction n with
    | zero =>
      intro g _ hg
      obtain ⟨c,hc⟩ := hπ g (by simpa [MonoidHom.mem_ker] using hg)
      exact ⟨c, fun x _ => hc x⟩
    | succ n ih =>
      intro s hs hcentral
      have hcomm (g : G) (hg : g ∈ blockStab ρ U) :
          ∃ d : k, ∀ x ∈ U, ρ ⁅s,g⁆ x = d • x := by
        apply ih
        · rw [commutatorElement_def]
          exact mul_mem (mul_mem (mul_mem hs hg) (inv_mem hs)) (inv_mem hg)
        · rw [map_commutatorElement]
          exact Subgroup.mem_upperCentralSeries_succ_iff.mp hcentral (π g)
      let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU.1
      let f : End k U := (ρ s).restrict (fun _ hx => blockMem ρ hs hx)
      obtain ⟨c,hc⟩ := f.exists_eigenvalue
      obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
      have he : U ⊓ End.eigenspace (ρ s) c ≠ ⊥ := by
        intro hbot
        have mem : v.val ∈ U ⊓ End.eigenspace (ρ s) c :=
          ⟨v.property, End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)⟩
        rw [hbot] at mem
        exact hv.2 (Subtype.ext (Submodule.mem_bot k |>.mp mem))
      have hle : U ≤ U ⊓ End.eigenspace (ρ s) c :=
        le_of_eq (eq_of_le_of_not_lt inf_le_left (hmin _ (refineOrbit ρ U hU s hs hcomm c he))).symm
      exact ⟨c, fun x hx => End.mem_eigenspace_iff.mp (hle hx).2⟩
  exact fun g hg => step (Group.nilpotencyClass Q) g hg
    (by rw [Subgroup.upperCentralSeries_nilpotencyClass]; exact Subgroup.mem_top _)

omit [IsAlgClosed k] in
private theorem existsSeparated [Nontrivial V] :
    ∃ U : Submodule k V, Separated ρ U ∧ ∀ E, Separated ρ E → ¬ E < U := by
  apply wellFounded_lt.has_min {U | Separated ρ U}
  refine ⟨⊤, top_ne_bot, ⊥, disjoint_bot_right, fun g => Or.inl ?_⟩
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact (ρ.apply_bijective g).2

end Blocks

section Inducing

variable {k V G Q : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Group G] [Group Q] (ρ : Representation k G V)

private theorem subnormalLift [Group.IsNilpotent Q] [Finite Q]
    (π : G →* Q) (H : Subgroup G) (h : π.ker ≤ H) : H.IsSubnormal := by
  have sub (L : Subgroup Q) : L.IsSubnormal := by
    induction L using (wellFounded_gt (α := Subgroup Q)).induction with
    | h L ih =>
      by_cases hL : L = ⊤
      · rw [hL]; exact .top
      have hlt := Group.normalizerCondition_of_isNilpotent L (lt_top_iff_ne_top.mpr hL)
      exact .step _ _ hlt.le (ih _ hlt) ((Subgroup.normal_subgroupOf_iff_le_normalizer hlt.le).mpr le_rfl)
  have hh := (sub (H.map π)).comap π
  rwa [Subgroup.comap_map_eq_self h] at hh

private theorem lineCharacter (H : Subgroup G) (v : V) (hv : v ≠ 0)
    (h : ∀ g ∈ H, ∃ a : k, ρ g v = a • v) :
    ∃ χ : H →* kˣ, ∀ g : H, ρ g.val v = (χ g : k) • v := by
  choose c hc using fun g : H => h g g.property
  let f : H →* k := {
    toFun := c
    map_one' := by
      apply smul_left_injective k hv
      dsimp only
      rw [← hc, Subgroup.coe_one, map_one, one_smul]
      rfl
    map_mul' := fun g l => by
      apply smul_left_injective k hv
      dsimp only
      rw [← hc, Subgroup.coe_mul, map_mul, End.mul_apply, hc, map_smul, hc, mul_smul]
      exact smul_comm _ _ _ }
  exact ⟨f.toHomUnits, hc⟩

private theorem orbitSpans [Representation.IsIrreducible ρ] (v : V) (hv : v ≠ 0) :
    span k (Set.range fun g => ρ g v) = ⊤ := by
  let W : Subrepresentation ρ := {
    toSubmodule := span k (Set.range fun g => ρ g v)
    apply_mem_toSubmodule := by
      intro g x hx
      change x ∈ (span k (Set.range fun g => ρ g v)).comap (ρ g)
      refine (show span k (Set.range fun g => ρ g v) ≤ _ from span_le.mpr ?_) hx
      rintro _ ⟨b,rfl⟩
      change ρ g (ρ b v) ∈ span k (Set.range fun h => ρ h v)
      exact subset_span ⟨g*b, by simp [End.mul_apply]⟩ }
  have hm : v ∈ W.toSubmodule := subset_span ⟨1, by simp⟩
  rcases eq_bot_or_eq_top W with hb | ht
  · rw [hb] at hm
    exact (hv ((Submodule.mem_bot k).mp hm)).elim
  · exact congrArg Subrepresentation.toSubmodule ht

private theorem cosetSpans [Representation.IsIrreducible ρ]
    (H : Subgroup G) (χ : H →* kˣ) (v : V) (hv : v ≠ 0)
    (hχ : ∀ h : H, ρ h.val v = (χ h : k) • v)
    (s : G ⧸ H → G) (hs : ∀ i, (s i : G ⧸ H) = i) :
    span k (Set.range fun i => ρ (s i) v) = ⊤ := by
  apply top_unique
  rw [← orbitSpans ρ v hv]
  apply span_le.mpr
  rintro _ ⟨g,rfl⟩
  let i : G ⧸ H := g
  let h : H := ⟨(s i)⁻¹ * g, QuotientGroup.eq.mp (hs i)⟩
  have hh : s i * h.val = g := mul_inv_cancel_left _ _
  have he : ρ g v = (χ h : k) • ρ (s i) v := by
    conv_lhs => rw [← hh, map_mul, End.mul_apply, hχ, map_smul]
  change ρ g v ∈ span k (Set.range fun j => ρ (s j) v)
  rw [he]
  exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

private theorem cosetIndependent (H : Subgroup G) (v : V)
    (B : Submodule k V) (hv : v ∉ B) (hB : ∀ g ∉ H, ρ g v ∈ B)
    (s : G ⧸ H → G) (hs : ∀ i, (s i : G ⧸ H) = i) :
    LinearIndependent k (fun i => ρ (s i) v) := by
  rw [linearIndependent_iff_notMem_span]
  intro i hi
  have hle : span k ((fun j => ρ (s j) v) '' (Set.univ \ {i})) ≤ B.comap (ρ (s i)⁻¹) := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hne : (s i)⁻¹ * s j ∉ H := by
      intro hh
      have he : (s i : G ⧸ H) = (s j : G ⧸ H) := QuotientGroup.eq.mpr hh
      rw [hs,hs] at he
      exact hj.2 he.symm
    have hm := hB _ hne
    rw [map_mul, End.mul_apply] at hm
    exact hm
  have : ρ (s i)⁻¹ (ρ (s i) v) ∈ B := hle hi
  exact hv (by simpa using this)

end Inducing

/-- The induction step of §5.3 for a possibly infinite group with finite nilpotent
projective image. The character is genuine. Its translates, one per coset, give
a basis for any choice of representatives, exhibiting the induced representation. -/
theorem monomial_of_nilpotent_projective_proof
    {k V G Q : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] [Group G] [Group Q] [Finite Q] [Group.IsNilpotent Q]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ] (π : G →* Q)
    (hπ : ∀ g ∈ π.ker, ∃ c : k, ∀ x : V, ρ g x = c • x) :
    ∃ (H : Subgroup G) (χ : H →* kˣ) (v : V),
      π.ker ≤ H ∧ H.FiniteIndex ∧ H.IsSubnormal ∧ v ≠ 0 ∧
      (∀ h : H, ρ h.val v = (χ h : k) • v) ∧
      ∀ s : G ⧸ H → G, (∀ i, (s i : G ⧸ H) = i) →
        LinearIndependent k (fun i => ρ (s i) v) ∧
        Submodule.span k (Set.range fun i => ρ (s i) v) = ⊤ := by
  obtain ⟨U,hU,hmin⟩ := existsSeparated ρ
  let H := blockStab ρ U
  have hker : π.ker ≤ H := by
    intro g hg
    obtain ⟨c,hc⟩ := hπ g hg
    show U.map (ρ g) = U
    apply Submodule.eq_of_le_of_finrank_le _
      (U.equivMapOfInjective (ρ g) (ρ.apply_bijective g).1).finrank_eq.le
    rintro _ ⟨x,hx,rfl⟩
    rw [hc]
    exact U.smul_mem _ hx
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  have hscalar (g : G) (hg : g ∈ H) : ∃ a : k, ρ g v = a • v := by
    obtain ⟨a,ha⟩ := scalarOnMinimal ρ π hπ U hU hmin g hg
    exact ⟨a,ha v hv⟩
  obtain ⟨χ,hχ⟩ := lineCharacter ρ H v hv0 hscalar
  obtain ⟨_,B,hd,hB⟩ := hU
  have hvB : v ∉ B := fun h => hv0 (Submodule.disjoint_def.mp hd _ hv h)
  have hout (g : G) (hg : g ∉ H) : ρ g v ∈ B :=
    (hB g).resolve_left hg (Submodule.mem_map_of_mem hv)
  exact ⟨H, χ, v, hker, Subgroup.finiteIndex_of_le hker, subnormalLift π H hker, hv0, hχ,
    fun s hs => ⟨cosetIndependent ρ H v B hvB hout s hs, cosetSpans ρ H χ v hv0 hχ s hs⟩⟩

end StrongTateHK
