-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace StrongTateHK

variable {α : Type*}

private theorem countString [DecidableEq α] (s : α × ℕ) (a : α) (m : ℕ) :
    (stringSupport s).count (a, (m : ℤ)) =
      (if (a,m) = s then 1 else 0) + (stringSupport s).count (a, (m : ℤ) + 2) := by
  have nd : (stringSupport s).Nodup := by
    apply (Multiset.nodup_range _).map
    intro i j hij
    have : 2 * (i : ℤ) - s.2 = 2 * (j : ℤ) - s.2 := congrArg Prod.snd hij
    omega
  by_cases he : (a,m) = s
  · subst s
    have hin : (a, (m : ℤ)) ∈ stringSupport (a,m) :=
      Multiset.mem_map.mpr ⟨m, Multiset.mem_range.mpr (Nat.lt_succ_self m),
        Prod.ext rfl (show 2 * (m : ℤ) - m = m by omega)⟩
    have hout : (a, (m : ℤ) + 2) ∉ stringSupport (a,m) := by
      simp only [stringSupport, Multiset.mem_map, Multiset.mem_range, Prod.mk.injEq]
      rintro ⟨k,hk,_,heq⟩
      omega
    rw [ite_eq_left rfl, Multiset.count_eq_one_of_mem nd hin, Multiset.count_eq_zero_of_notMem hout,
      add_zero]
  rw [ite_eq_right he, zero_add]
  have hm : (a, (m : ℤ)) ∈ stringSupport s ↔ (a, (m : ℤ) + 2) ∈ stringSupport s := by
    simp only [stringSupport, Multiset.mem_map, Multiset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨k,hk,ha,h⟩
      have hne : m ≠ s.2 := fun h' => he (Prod.ext ha.symm h')
      exact ⟨k+1, by omega, ha, by omega⟩
    · rintro ⟨k,hk,ha,h⟩
      exact ⟨k-1, by omega, ha, by omega⟩
  by_cases h : (a, (m : ℤ)) ∈ stringSupport s
  · rw [Multiset.count_eq_one_of_mem nd h, Multiset.count_eq_one_of_mem nd (hm.mp h)]
  · rw [Multiset.count_eq_zero_of_notMem h, Multiset.count_eq_zero_of_notMem (mt hm.mpr h)]

/-- At a fixed bounded type, take a first difference within one parity class. -/
theorem stringCount [DecidableEq α] (S : Multiset (α × ℕ)) (a : α) (m : ℕ) :
    (support S).count (a, (m : ℤ)) =
      S.count (a,m) + (support S).count (a, (m : ℤ) + 2) := by
  induction S using Multiset.induction_on with
  | empty => simp [support]
  | cons s S ih =>
    simp only [support, Multiset.cons_bind, Multiset.count_add, Multiset.count_cons] at *
    rw [countString s a m, ih]
    split_ifs <;> omega

/-- Reconstruction of all string lengths, including repeated strings of the same type. -/
theorem sec7_2_support_determines_proof {α : Type*} [DecidableEq α] (S S' : Multiset (α × ℕ))
    (h : support S = support S') : S = S' := by
  apply Multiset.ext.mpr
  rintro ⟨a, m⟩
  have hh := stringCount S a m
  rw [h, stringCount S' a m] at hh
  exact (Nat.add_right_cancel hh).symm

theorem sec7_2_count_proof {α : Type*} [DecidableEq α] (S : Multiset (α × ℕ)) (ρ : α) (m : ℕ) :
    ((support S).count (ρ, (m : ℤ)) : ℤ) - (support S).count (ρ, (m : ℤ) + 2) = S.count (ρ, m) := by
  rw [stringCount]
  omega

theorem sec7_2_center_zero_proof (c : ℝ) (hc : |c| < 1 / 2) (hk : ∃ k : ℤ, 2 * c = k) : c = 0 := by
  obtain ⟨k,hk⟩ := hk
  have hc' := abs_lt.mp hc
  have hl : (-1 : ℝ) < k := by linarith
  have hu : (k : ℝ) < 1 := by linarith
  have hlo : (-1 : ℤ) < k := by exact_mod_cast hl
  have hup : k < 1 := by exact_mod_cast hu
  have : k = 0 := by omega
  rw [this, Int.cast_zero] at hk
  linarith

end StrongTateHK
