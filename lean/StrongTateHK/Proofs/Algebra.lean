-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongTateHK.Defs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Proofs: algebraic rows

Proofs of the algebraic rows of `StrongTateHK.Paper.Statements`: §2.1 (hyperbolic planes and the
diagonal embedding), §3.1 (scalar sign, odd split, formula (3.3)), §4.3 (dihedral plane),
§5.4 (normal / subnormal subgroups, linear characters) and §7.5 (signs and real traces).
-/

public section

open Matrix

namespace StrongTateHK

/-! ## §2.1 -/

theorem sec2_1_hyperbolic_basis_proof {K : Type*} [CommRing K] (i j : Fin 3) :
    hyp3 (Pi.single i ((1 : K), 0)) (Pi.single j (1, 0)) = 0 ∧
    hyp3 (Pi.single i ((0 : K), 1)) (Pi.single j (0, 1)) = 0 ∧
    hyp3 (Pi.single i ((1 : K), 0)) (Pi.single j (0, 1)) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hyp3, Fin.sum_univ_three, Pi.single_apply]

theorem sec2_1_diagonal_embedding_proof {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a : Fin 3 → K) :
    Function.Injective (diagEmbed a) ∧
    (∀ x y, diagEmbed a (x + y) = diagEmbed a x + diagEmbed a y) ∧
    (∀ (c : K) x, diagEmbed a (c • x) = c • diagEmbed a x) ∧
    ∀ x y, hyp3 (diagEmbed a x) (diagEmbed a y) = ∑ i, a i * x i * y i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    funext i
    have := congrArg (fun v => (v i).1) hxy
    simpa [diagEmbed] using this
  · intro x y
    funext i
    simp [diagEmbed, add_mul]
  · intro c x
    funext i
    simp [diagEmbed, mul_assoc]
  · intro x y
    unfold hyp3 diagEmbed
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring

/-! ## §3.1 -/

theorem sec3_1_scalar_sign_proof {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hB : B ≠ 0) (c : K)
    (hc : ∀ v w, B (c • v) (c • w) = B v w) : c ^ 2 = 1 := by
  obtain ⟨v, w, hvw⟩ : ∃ v w, B v w ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hB (LinearMap.ext₂ fun v w => by simpa using hcon v w)
  have h := hc v w
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hmul : (c ^ 2 - 1) * B v w = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' hvw

/-- An isometry of a nondegenerate form has determinant squaring to one. -/
private theorem det_sq_of_isIsometry {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M g : Matrix n n K} (hM : M.det ≠ 0) (hg : IsIsometry M g) : g.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hg
  rw [det_mul, det_mul, det_transpose] at h
  have hmul : (g.det ^ 2 - 1) * M.det = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' hM

/-- A scalar multiple `c • g` of an isometry with `c ^ 2 = 1` is an isometry. -/
private theorem isIsometry_smul_of_sq {n K : Type*} [Fintype n] [Field K] {M g : Matrix n n K}
    {c : K} (hc : c ^ 2 = 1) (hg : IsIsometry M g) : IsIsometry M (c • g) := by
  unfold IsIsometry at *
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hg, ← sq, hc,
    one_smul]

/-- In odd dimension, `det (det g • g) = 1` when `det g ^ 2 = 1`. -/
private theorem det_smul_self_eq_one {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (hodd : Odd (Fintype.card n)) {g : Matrix n n K} (hg2 : g.det ^ 2 = 1) :
    (g.det • g).det = 1 := by
  obtain ⟨k, hk⟩ := hodd
  rw [det_smul, hk, ← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, hg2, one_pow]

theorem sec3_1_odd_split_proof {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (hodd : Odd (Fintype.card n)) (M g : Matrix n n K) (hM : M.det ≠ 0) (hg : IsIsometry M g) :
    (g.det = 1 ∨ g.det = -1) ∧ IsIsometry M (g.det • g) ∧ (g.det • g).det = 1 ∧
    g = g.det • (g.det • g) ∧
    ∀ (ε : K) (h : Matrix n n K), (ε = 1 ∨ ε = -1) → h.det = 1 → g = ε • h →
      ε = g.det ∧ h = g.det • g := by
  have h2 := det_sq_of_isIsometry hM hg
  have hpm : g.det = 1 ∨ g.det = -1 := mul_self_eq_one_iff.mp (by rw [← sq]; exact h2)
  refine ⟨hpm, isIsometry_smul_of_sq h2 hg, det_smul_self_eq_one hodd h2, ?_, ?_⟩
  · rw [smul_smul, ← sq, h2, one_smul]
  · intro ε h hε hh hgε
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hdet : g.det = ε := by
      obtain ⟨k, hk⟩ := hodd
      rw [hgε, det_smul, hh, mul_one, hk, pow_succ, pow_mul, hε2, one_pow, one_mul]
    refine ⟨hdet.symm, ?_⟩
    rw [hdet, hgε, smul_smul, ← sq, hε2, one_smul]

theorem formula_3_3_proof {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [AddCommGroup V]
    [Module K V] (hodd : Odd (Fintype.card n)) (M : Matrix n n K) (hM : M.det ≠ 0)
    (s : Matrix n n K → Module.End K V)
    (hs : ∀ a b, IsIsometry M a → IsIsometry M b → a.det = 1 → b.det = 1 → s (a * b) = s a * s b)
    (i : ℕ) (g h : Matrix n n K) (hg : IsIsometry M g) (hh : IsIsometry M h) :
    (g * h).det ^ i • s ((g * h).det • (g * h)) =
      (g.det ^ i • s (g.det • g)) * (h.det ^ i • s (h.det • h)) := by
  have hg2 := det_sq_of_isIsometry hM hg
  have hh2 := det_sq_of_isIsometry hM hh
  have hmul : (g * h).det • (g * h) = (g.det • g) * (h.det • h) := by
    rw [det_mul, smul_mul_smul_comm]
  rw [hmul, hs _ _ (isIsometry_smul_of_sq hg2 hg) (isIsometry_smul_of_sq hh2 hh)
    (det_smul_self_eq_one hodd hg2) (det_smul_self_eq_one hodd hh2), det_mul, mul_pow,
    smul_mul_smul_comm]

/-! ## §4.3 -/

theorem sec4_3_dihedral_relations_proof :
    quarterTurn ^ 4 = 1 ∧ quarterTurn ^ 2 ≠ 1 ∧ reflection ^ 2 = 1 ∧
    reflection * quarterTurn * reflection = quarterTurn ^ 3 := by
  have hq2 : quarterTurn ^ 2 = !![-1, 0; 0, -1] := by
    rw [sq, quarterTurn, mul_fin_two]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 4 = 2 * 2 from rfl, pow_mul, hq2, sq, mul_fin_two, one_fin_two]; norm_num
  · rw [hq2, one_fin_two]
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · rw [sq, reflection, mul_fin_two, one_fin_two]; norm_num
  · rw [pow_succ, hq2, reflection, quarterTurn, mul_fin_two, mul_fin_two, mul_fin_two]; norm_num

theorem sec4_3_commutant_proof (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h₁ : A * quarterTurn = quarterTurn * A) (h₂ : A * reflection = reflection * A) :
    ∃ c : ℚ, A = scalar (Fin 2) c := by
  refine ⟨A 0 0, ?_⟩
  rw [eta_fin_two A, quarterTurn, mul_fin_two, mul_fin_two] at h₁
  rw [eta_fin_two A, reflection, mul_fin_two, mul_fin_two] at h₂
  have e1 := congrFun (congrFun h₁ 0) 0
  have e2 := congrFun (congrFun h₁ 0) 1
  have e3 := congrFun (congrFun h₂ 0) 1
  have e4 := congrFun (congrFun h₂ 1) 0
  simp at e1 e2 e3 e4
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar_apply, diagonal] <;> linarith

theorem sec4_3_quarter_turn_proof (v : Fin 2 → ℚ) (c : ℚ) (h : quarterTurn *ᵥ v = c • v) :
    v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [quarterTurn, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 0 := by linear_combination (v 0) * h1 - (v 1) * h0
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  funext i
  fin_cases i <;> simp [hv0, hv1]

/-! ## §5.4 -/

/-- If `x ^ p = 1` with `p` odd and `x ^ 2 ∈ H`, then `x ∈ H`. -/
private theorem mem_of_sq_mem_of_pow_odd {G : Type*} [Group G] {p : ℕ} (hp : Odd p) {x : G}
    (hx : x ^ p = 1) (H : Subgroup G) (h : x ^ 2 ∈ H) : x ∈ H := by
  obtain ⟨k, rfl⟩ := hp
  have hxk : x = (x ^ 2) ^ (k + 1) := by
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, hx, one_mul]
  rw [hxk]
  exact H.pow_mem h _

/-- If `w ∈ N` (normal) inverts `x` by conjugation and `x ^ p = 1`, `p` odd, then `x ∈ N`. -/
private theorem mem_of_conj_eq_inv {G : Type*} [Group G] {p : ℕ} (hp : Odd p) {x w : G}
    (hx : x ^ p = 1) (N : Subgroup G) [hN : N.Normal] (hw : w ∈ N) (hwx : w * x * w⁻¹ = x⁻¹) :
    x ∈ N := by
  apply mem_of_sq_mem_of_pow_odd hp hx N
  have h1 : x * w * x⁻¹ ∈ N := hN.conj_mem w hw x
  have h2 : x * w * x⁻¹ * w⁻¹ = x ^ 2 := by
    calc x * w * x⁻¹ * w⁻¹ = x * (w * x * w⁻¹)⁻¹ := by group
    _ = x ^ 2 := by rw [hwx, inv_inv, sq]
  rw [← h2]
  exact N.mul_mem h1 (N.inv_mem hw)

theorem sec5_4_normal_proof {G : Type*} [Group G] {p : ℕ} (hp : Odd p) {x y z u : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z = x * y * x⁻¹ * y⁻¹)
    (hzc : ∀ g : G, g * z = z * g) (hux : u * x * u⁻¹ = x⁻¹) (huy : u * y * u⁻¹ = y⁻¹)
    (hgen : Subgroup.closure {x, y, u} = ⊤) (N : Subgroup G) [N.Normal]
    (hN : u ∈ N ∨ z * u ∈ N) : N = ⊤ := by
  have hzconj : ∀ a b : G, u * a * u⁻¹ = b → z * u * a * (z * u)⁻¹ = b := by
    intro a b hab
    calc z * u * a * (z * u)⁻¹ = z * (u * a * u⁻¹) * z⁻¹ := by group
    _ = b := by rw [hab, ← hzc b, mul_inv_cancel_right]
  have hxy : x ∈ N ∧ y ∈ N := by
    rcases hN with h | h
    · exact ⟨mem_of_conj_eq_inv hp hx N h hux, mem_of_conj_eq_inv hp hy N h huy⟩
    · exact ⟨mem_of_conj_eq_inv hp hx N h (hzconj _ _ hux),
        mem_of_conj_eq_inv hp hy N h (hzconj _ _ huy)⟩
  have hzN : z ∈ N := by
    rw [hz]
    exact N.mul_mem (N.mul_mem (N.mul_mem hxy.1 hxy.2) (N.inv_mem hxy.1)) (N.inv_mem hxy.2)
  have huN : u ∈ N := by
    rcases hN with h | h
    · exact h
    · have := N.mul_mem (N.inv_mem hzN) h
      rwa [inv_mul_cancel_left] at this
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact hxy.1
  · exact hxy.2
  · exact huN

theorem sec5_4_subnormal_proof {G : Type*} [Group G] {p : ℕ} (hp : Odd p) {x y z u : G}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z = x * y * x⁻¹ * y⁻¹)
    (hzc : ∀ g : G, g * z = z * g) (hux : u * x * u⁻¹ = x⁻¹) (huy : u * y * u⁻¹ = y⁻¹)
    (hgen : Subgroup.closure {x, y, u} = ⊤) (H : Subgroup G) (hH : H.IsSubnormal)
    (hu : ∃ g : G, g * u * g⁻¹ ∈ H ∨ g * (z * u) * g⁻¹ ∈ H) : H = ⊤ := by
  induction hH with
  | top => rfl
  | step H' K h_le hSubn hN ih =>
    have hK : K = ⊤ := by
      obtain ⟨g, hg⟩ := hu
      exact ih ⟨g, hg.imp (fun h => h_le h) (fun h => h_le h)⟩
    subst hK
    have hHn : H'.Normal :=
      ⟨fun n hn g => (Subgroup.normal_subgroupOf_iff h_le).mp hN n g hn (Subgroup.mem_top g)⟩
    obtain ⟨g, hg⟩ := hu
    apply sec5_4_normal_proof hp hx hy hz hzc hux huy hgen H'
    rcases hg with h | h
    · left
      have := hHn.conj_mem _ h g⁻¹
      simpa [mul_assoc] using this
    · right
      have := hHn.conj_mem _ h g⁻¹
      simpa [mul_assoc] using this

theorem sec5_4_linear_character_proof {G M : Type*} [Group G] [CommGroup M] (χ : G →* M)
    (x y u : G) : χ (x * y * x⁻¹ * y⁻¹ * u) = χ u := by
  simp only [map_mul, map_inv]
  rw [mul_inv_cancel_comm, mul_inv_cancel, one_mul]

/-! ## §7.5 -/

theorem sec7_5_sign_proof {R : Type*} [Ring R] (d f : ℕ) (hf : 1 ≤ f) :
    (-1 : R) ^ (d * (f - 1)) * (-1) ^ (d * f) = (-1) ^ d := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [← pow_add, Nat.add_sub_cancel, show d * g + d * (g + 1) = 2 * (d * g) + d by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- The alternating sum `∑_{k=0}^{a} (-1)^k` is `1` for `a` even and `0` for `a` odd. -/
private theorem sum_range_succ_neg_one_pow {R : Type*} [Ring R] (a : ℕ) :
    ∑ k ∈ Finset.range (a + 1), (-1 : R) ^ k = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with hn | hn
    · have hn1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one
      simp [hn, hn1, hn.add_one.neg_one_pow]
    · have hn0 : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      simp [hn0, hn.add_one, hn.add_one.neg_one_pow]

theorem sec7_5_real_traces_proof (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), Complex.I ^ (a - k) * (-Complex.I) ^ k =
      if Even a then (-1) ^ (a / 2) else 0) ∧
    (∑ k ∈ Finset.range (a + 1), (1 : ℤ) ^ (a - k) * (-1) ^ k = if Even a then 1 else 0) := by
  constructor
  · have hterm : ∀ k ∈ Finset.range (a + 1),
        Complex.I ^ (a - k) * (-Complex.I) ^ k = Complex.I ^ a * (-1) ^ k := by
      intro k hk
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [neg_pow, mul_left_comm, pow_sub_mul_pow _ hka, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_succ_neg_one_pow]
    split_ifs with ha
    · obtain ⟨r, rfl⟩ := ha
      rw [mul_one, ← two_mul, pow_mul, Complex.I_sq, Nat.mul_div_cancel_left _ two_pos]
    · exact mul_zero _
  · simp only [one_pow, one_mul]
    exact sum_range_succ_neg_one_pow a

end StrongTateHK
