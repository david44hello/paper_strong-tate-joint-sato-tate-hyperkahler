-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module

public section

namespace StrongTateHK

section Weighted
variable (A : Type*) [AddCommGroup A]

/- One Bézout step. The zero row needs its own unimodular completion. -/
private theorem completeRow (a b : ℤ) :
    ∃ p q u v : ℤ, gcd a b * p = a ∧ gcd a b * q = b ∧ p*u + q*v = 1 := by
  obtain ⟨p, hp⟩ := gcd_dvd_left a b
  obtain ⟨q, hq⟩ := gcd_dvd_right a b
  by_cases h : gcd a b = 0
  · rw [h, zero_mul] at hp hq
    exact ⟨1, 0, 1, 0, by simp [hp, hq]⟩
  refine ⟨p, q, a.gcdA b, a.gcdB b, hp.symm, hq.symm, ?_⟩
  apply mul_left_cancel₀ h
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← hp, ← hq, mul_one, ← Int.gcd_eq_gcd_ab,
    Int.coe_gcd]

private theorem reducePair (a b : ℤ) :
    ∃ e : (A × A) ≃+ (A × A), ∀ x y : A, a • x + b • y = gcd a b • (e (x,y)).1 := by
  obtain ⟨p, q, u, v, ha, hb, h⟩ := completeRow a b
  let e : (A × A) ≃+ (A × A) := {
    toFun := fun (x,y) => (p • x + q • y, u • y - v • x)
    invFun := fun (z,w) => (u • z - q • w, v • z + p • w)
    left_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> dsimp
      · calc
          _ = (p*u + q*v) • x := by module
          _ = x := by rw [h, one_smul]
      · calc
          _ = (p*u + q*v) • y := by module
          _ = y := by rw [h, one_smul]
    right_inv := by
      rintro ⟨z,w⟩
      apply Prod.ext <;> dsimp
      · calc
          _ = (p*u + q*v) • z := by module
          _ = z := by rw [h, one_smul]
      · calc
          _ = (p*u + q*v) • w := by module
          _ = w := by rw [h, one_smul]
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,w⟩
      apply Prod.ext <;> dsimp <;> module }
  refine ⟨e, fun x y => ?_⟩
  change a • x + b • y = gcd a b • (p • x + q • y)
  rw [smul_add, ← mul_smul, ← mul_smul, ha, hb]

/-- The change of coordinates uses only integer operations, including on groups with torsion. -/
theorem reduceWeights {n : ℕ} (w : Fin (n+1) → ℤ) :
    ∃ e : (Fin (n+1) → A) ≃+ (A × (Fin n → A)), ∀ x,
      (∑ i, w i • x i) = Finset.univ.gcd w • (e x).1 := by
  induction n with
  | zero =>
    let split := (Fin.consLinearEquiv ℤ (fun _ : Fin 1 => A)).symm.toAddEquiv
    have hg : Finset.univ.gcd w = |w 0| := by
      rw [Fin.univ_succ 0, Finset.gcd_cons, ← Int.coe_gcd]
      simp
    by_cases h : 0 ≤ w 0
    · refine ⟨split, fun x => ?_⟩
      change (∑ i, w i • x i) = Finset.univ.gcd w • x 0
      rw [Fin.sum_univ_succ, hg, abs_of_nonneg h]
      simp
    · refine ⟨split.trans (AddEquiv.prodCongr (AddEquiv.neg A) (AddEquiv.refl _)), fun x => ?_⟩
      change (∑ i, w i • x i) = Finset.univ.gcd w • (-x 0)
      rw [Fin.sum_univ_succ, hg, abs_of_neg (lt_of_not_ge h)]
      simp
  | succ n ih =>
    let tail : Fin (n+1) → ℤ := fun i => w i.succ
    obtain ⟨e, he⟩ := ih tail
    obtain ⟨t, ht⟩ := reducePair A (w 0) (Finset.univ.gcd tail)
    let split := (Fin.consLinearEquiv ℤ (fun _ : Fin (n+2) => A)).symm.toAddEquiv
    let join := (Fin.consLinearEquiv ℤ (fun _ : Fin (n+1) => A)).toAddEquiv
    refine ⟨split.trans ((AddEquiv.prodCongr (AddEquiv.refl A) e).trans
      (AddEquiv.prodAssoc.symm.trans ((AddEquiv.prodCongr t (AddEquiv.refl _)).trans
        (AddEquiv.prodAssoc.trans (AddEquiv.prodCongr (AddEquiv.refl A) join))))), fun x => ?_⟩
    have hg : Finset.univ.gcd w = gcd (w 0) (Finset.univ.gcd tail) := by
      rw [Fin.univ_succ (n+1), Finset.gcd_cons, Finset.map_eq_image, Finset.gcd_image]
      rfl
    rw [Fin.sum_univ_succ, hg]
    change w 0 • x 0 + (∑ i, tail i • x i.succ) =
      gcd (w 0) (Finset.univ.gcd tail) • (t (x 0, (e (fun i => x i.succ)).1)).1
    rw [he (fun i => x i.succ), ht]

private theorem splitKernel {n : ℕ} (w : Fin (n+1) → ℤ)
    (K : AddSubgroup (Fin (n+1) → A))
    (hK : ∀ x, x ∈ K ↔ (∑ i, w i • x i) = 0) :
    Nonempty (K ≃+ ((Fin n → A) × AddSubgroup.torsionBy A (Finset.univ.gcd w))) := by
  obtain ⟨e, he⟩ := reduceWeights A w
  have h (x : Fin (n+1) → A) :
      x ∈ K ↔ (e x).1 ∈ AddSubgroup.torsionBy A (Finset.univ.gcd w) := by
    rw [hK, he]
    rfl
  refine ⟨{
    toFun := fun x => ((e x.val).2, ⟨(e x.val).1, (h x.val).mp x.property⟩)
    invFun := fun y => ⟨e.symm (y.2.val, y.1), (h _).mpr (by rw [e.apply_symm_apply]; exact y.2.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := by
      intro y
      apply Prod.ext
      · exact congrArg Prod.snd (e.apply_symm_apply (y.2.val, y.1))
      · exact Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (y.2.val, y.1)))
    map_add' := by
      intro x y
      apply Prod.ext
      · exact congrArg Prod.snd (map_add e x.val y.val)
      · exact Subtype.ext (congrArg Prod.fst (map_add e x.val y.val)) }⟩

end Weighted

open Matrix

theorem formula_4_2_unimodular_proof (t : ℕ) (lam : Fin (t + 1) → ℤ) :
    ∃ U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ, IsUnit U.det ∧
      lam ᵥ* U = Pi.single 0 (Finset.univ.gcd lam) := by
  obtain ⟨e, he⟩ := reduceWeights ℤ lam
  let split := (Fin.consLinearEquiv ℤ (fun _ : Fin (t+1) => ℤ)).symm.toAddEquiv
  let f : (Fin (t+1) → ℤ) ≃ₗ[ℤ] (Fin (t+1) → ℤ) := (split.trans e.symm).toIntLinearEquiv
  refine ⟨LinearMap.toMatrix' f.toLinearMap, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, LinearMap.isUnit_toMatrix'_iff]
    exact (Module.End.isUnit_iff _).mpr f.bijective
  · funext j
    rw [vecMul_apply_eq_sum]
    simp_rw [LinearMap.toMatrix'_apply]
    let y : Fin (t+1) → ℤ := Pi.single j 1
    have h : e (f y) = split y := e.apply_symm_apply (split y)
    change (∑ i, lam i * f y i) = (Pi.single 0 (Finset.univ.gcd lam) : Fin (t+1) → ℤ) j
    have h' := he (f y)
    rw [h] at h'
    change (∑ i, lam i • f y i) = Finset.univ.gcd lam • y 0 at h'
    simp only [zsmul_eq_mul, Int.cast_id] at h'
    rw [h']
    simp [y, Pi.single_apply, eq_comm]

theorem formula_4_2_matrix_proof (t : ℕ) (lam : Fin (t + 1) → ℤ) :
    ∃ U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ, IsUnit U.det ∧
      ∀ (A : Type) [AddCommGroup A] (y : Fin (t + 1) → A),
        weightedSum lam (fun i => ∑ j, U i j • y j) = 0 ↔ Finset.univ.gcd lam • y 0 = 0 := by
  obtain ⟨U, hU, hrow⟩ := formula_4_2_unimodular_proof t lam
  refine ⟨U, hU, fun A _ y => ?_⟩
  have h : (∑ i, lam i • ∑ j, U i j • y j) = Finset.univ.gcd lam • y 0 := by
    simp_rw [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    change (∑ j, (lam ᵥ* U) j • y j) = _
    rw [hrow]
    simp [Pi.single_apply, ite_smul]
  exact iff_of_eq (congrArg (· = 0) h)

theorem formula_4_2_proof {A : Type*} [AddCommGroup A] (t : ℕ) (lam : Fin (t + 1) → ℤ) :
    Nonempty ((weightedSum (A := A) lam).ker ≃+
      (Fin t → A) × AddSubgroup.torsionBy A (Finset.univ.gcd lam)) := by
  exact splitKernel A lam _ (fun _ => Iff.rfl)

end StrongTateHK
