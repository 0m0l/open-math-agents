import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Rebalancing Weight-7 Graph Directions over `ZMod 5`

Proves `OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1`:
for every invertible `n × n` matrix `A` over `ZMod 5` and every vector `v` with
`|supp(v)| + |supp(A v)| = 7`, there exists an invertible `n × n` matrix `B` and vector `u`
with `|supp(u)| = 3`, `|supp(B u)| = 4`, such that any nowhere-zero witness for `B` lifts
back to `A`.

Method:
1. Define the elementary complementary-basis pivot `pivotB A i₀ j₀` (for `A j₀ i₀ ≠ 0` and
   `A⁻¹ i₀ j₀ ≠ 0`), prove its exact inverse is `pivotB A⁻¹ j₀ i₀`, derive its closed-form
   entries, and prove nowhere-zero lifting.
2. By inversion `(A, v) ↦ (A⁻¹, A v)`, reduce to `|supp(v)| ∈ {1, 2, 3}`.
3. For `(|S|, |T|) = (1, 6)`, at most two pivots reach `(2, 5)`.
4. For `(|S|, |T|) = (2, 5)`, if no single pivot in `Sᶜ × T` works and no pivot in `S × T`
   unlocks a pivot in `Sᶜ × T`, the 2×2-minor identity forces either a pigeonhole collision
   among 5 slopes in `(ZMod 5)ˣ` (size 4) or a pigeonhole collision among 3 zero-entries in
   `Bool` (size 2), yielding a contradiction.
-/

namespace OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance

section LinearAlgebra

variable {n : ℕ}

private lemma fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma z5_mul_inv {a : ZMod 5} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  have := fact_prime_five; exact mul_inv_cancel₀ ha

private lemma z5_mul_eq_zero {a b : ZMod 5} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have := fact_prime_five; exact mul_eq_zero.mp h

private lemma z5_mul_ne_zero {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have := fact_prime_five; exact mul_ne_zero ha hb

private lemma z5_inv_ne_zero {a : ZMod 5} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  have := fact_prime_five; exact inv_ne_zero ha

private lemma z5_mul_inv_rev (a b : ZMod 5) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have := fact_prime_five; exact mul_inv_rev a b

private lemma z5_inv_one : (1 : ZMod 5)⁻¹ = 1 := by
  have := fact_prime_five; exact inv_one

private def HasNZ (A : Matrix (Fin n) (Fin n) (ZMod 5)) : Prop :=
  ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

private def supp (v : Fin n → ZMod 5) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

private lemma mem_supp {v : Fin n → ZMod 5} {i : Fin n} :
    i ∈ supp v ↔ v i ≠ 0 := by
  simp [supp]

private lemma invert_step (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (v : Fin n → ZMod 5) :
    IsUnit A⁻¹.det ∧
    A⁻¹.mulVec (A.mulVec v) = v ∧
    (HasNZ A⁻¹ → HasNZ A) := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hdet : IsUnit A⁻¹.det := by
    rw [isUnit_iff_exists_inv]
    refine ⟨A.det, ?_⟩
    rw [← Matrix.det_mul, hA'A, Matrix.det_one]
  refine ⟨hdet, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hA'A, Matrix.one_mulVec]
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨y, x, hy, hx, ?_⟩
    rw [← hxy, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]

private def pivotPhi (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 5) :=
  fun r c => if r = i₀ then A j₀ c else if r = c then 1 else 0

private def pivotPhiInv (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 5) :=
  fun r c =>
    if r = i₀ then (if c = i₀ then (A j₀ i₀)⁻¹ else -(A j₀ i₀)⁻¹ * A j₀ c)
    else if r = c then 1 else 0

private def pivotPsi (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 5) :=
  fun r c => if r = j₀ then (if c = i₀ then 1 else 0) else A r c

private def pivotB (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 5) :=
  pivotPsi A i₀ j₀ * pivotPhiInv A i₀ j₀

private lemma pivotPhi_mul_pivotPhiInv (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (ha : A j₀ i₀ ≠ 0) :
    pivotPhi A i₀ j₀ * pivotPhiInv A i₀ j₀ = 1 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.one_apply, pivotPhi, pivotPhiInv]
  by_cases hr : r = i₀
  · subst hr
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [↓reduceIte]
    by_cases hc : c = r
    · subst c
      simp only [↓reduceIte]
      have h0 : ∑ x ∈ Finset.univ.erase r,
          A j₀ x * (if x = r then (A j₀ r)⁻¹ else if x = r then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
        simp [hxr]
      rw [h0, add_zero, z5_mul_inv ha]
    · simp only [hc, ↓reduceIte]
      have hsub : ∑ x ∈ Finset.univ.erase r,
          A j₀ x * (if x = r then -(A j₀ r)⁻¹ * A j₀ c else if x = c then 1 else 0) =
          A j₀ c := by
        rw [Finset.sum_eq_single c]
        · simp [hc]
        · intro x hx hxc
          have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
          simp [hxr, hxc]
        · intro hc_not
          exact absurd (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩) hc_not
      rw [hsub, if_neg (Ne.symm hc)]
      have h1 : A j₀ r * (-(A j₀ r)⁻¹ * A j₀ c) = -(A j₀ r * (A j₀ r)⁻¹) * A j₀ c := by ring
      rw [h1, z5_mul_inv ha]
      ring
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro x _ hxr
      have : (if r = x then (1 : ZMod 5) else 0) = 0 := if_neg (Ne.symm hxr)
      simp [this]
    · intro hr_not; exact absurd (Finset.mem_univ r) hr_not

private lemma pivotPhiInv_mul_pivotPhi (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (ha : A j₀ i₀ ≠ 0) :
    pivotPhiInv A i₀ j₀ * pivotPhi A i₀ j₀ = 1 := by
  have h1 := pivotPhi_mul_pivotPhiInv A i₀ j₀ ha
  have hdet : IsUnit (pivotPhi A i₀ j₀).det := by
    rw [isUnit_iff_exists_inv]
    refine ⟨(pivotPhiInv A i₀ j₀).det, ?_⟩
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hinv : (pivotPhi A i₀ j₀)⁻¹ = pivotPhiInv A i₀ j₀ := Matrix.inv_eq_right_inv h1
  rw [← hinv]
  exact Matrix.nonsing_inv_mul _ hdet

private lemma pivotPsi_inv_mul (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (i₀ j₀ : Fin n) :
    pivotPsi A⁻¹ j₀ i₀ * A = pivotPhi A i₀ j₀ := by
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  ext r c
  simp only [Matrix.mul_apply, pivotPsi, pivotPhi]
  by_cases hr : r = i₀
  · subst hr
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro x _ hxj; simp [hxj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · simp only [hr, ↓reduceIte]
    have h := congrFun (congrFun hA'A r) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma pivotPhi_inv_mul (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (i₀ j₀ : Fin n) :
    pivotPhi A⁻¹ j₀ i₀ * A = pivotPsi A i₀ j₀ := by
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  ext r c
  simp only [Matrix.mul_apply, pivotPhi, pivotPsi]
  by_cases hr : r = j₀
  · subst hr
    simp only [↓reduceIte]
    have h := congrFun (congrFun hA'A i₀) c
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr
      have : (if r = x then (1 : ZMod 5) else 0) = 0 := if_neg (Ne.symm hxr)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ r) h

private lemma pivotB_mul_inv (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (i₀ j₀ : Fin n) (ha : A j₀ i₀ ≠ 0) (hα : A⁻¹ i₀ j₀ ≠ 0) :
    pivotB A i₀ j₀ * pivotB A⁻¹ j₀ i₀ = 1 := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have h1 := pivotPhi_inv_mul A hA i₀ j₀
  have h2 := pivotPsi_inv_mul A hA i₀ j₀
  have h3 := pivotPhi_mul_pivotPhiInv A i₀ j₀ ha
  have h4 := pivotPhi_mul_pivotPhiInv A⁻¹ j₀ i₀ hα
  calc pivotB A i₀ j₀ * pivotB A⁻¹ j₀ i₀
      = pivotPsi A i₀ j₀ * pivotPhiInv A i₀ j₀ * (pivotPsi A⁻¹ j₀ i₀ * pivotPhiInv A⁻¹ j₀ i₀) := rfl
    _ = (pivotPhi A⁻¹ j₀ i₀ * A) * pivotPhiInv A i₀ j₀ *
          (pivotPsi A⁻¹ j₀ i₀ * pivotPhiInv A⁻¹ j₀ i₀) := by rw [h1]
    _ = pivotPhi A⁻¹ j₀ i₀ * (A * (pivotPhiInv A i₀ j₀ * (pivotPsi A⁻¹ j₀ i₀ * A)) * A⁻¹) *
          pivotPhiInv A⁻¹ j₀ i₀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A A⁻¹, hAA, Matrix.one_mul]
    _ = pivotPhi A⁻¹ j₀ i₀ * (A * (pivotPhiInv A i₀ j₀ * pivotPhi A i₀ j₀) * A⁻¹) *
          pivotPhiInv A⁻¹ j₀ i₀ := by rw [h2]
    _ = pivotPhi A⁻¹ j₀ i₀ * (A * 1 * A⁻¹) * pivotPhiInv A⁻¹ j₀ i₀ := by
        rw [pivotPhiInv_mul_pivotPhi A i₀ j₀ ha]
    _ = pivotPhi A⁻¹ j₀ i₀ * pivotPhiInv A⁻¹ j₀ i₀ := by rw [Matrix.mul_one, hAA, Matrix.mul_one]
    _ = 1 := h4

private lemma pivotB_inv_eq (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (i₀ j₀ : Fin n) (ha : A j₀ i₀ ≠ 0) (hα : A⁻¹ i₀ j₀ ≠ 0) :
    (pivotB A i₀ j₀)⁻¹ = pivotB A⁻¹ j₀ i₀ :=
  Matrix.inv_eq_right_inv (pivotB_mul_inv A hA i₀ j₀ ha hα)

private lemma pivotB_isUnit_det (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (i₀ j₀ : Fin n) (ha : A j₀ i₀ ≠ 0) (hα : A⁻¹ i₀ j₀ ≠ 0) :
    IsUnit (pivotB A i₀ j₀).det := by
  rw [isUnit_iff_exists_inv]
  refine ⟨(pivotB A⁻¹ j₀ i₀).det, ?_⟩
  rw [← Matrix.det_mul, pivotB_mul_inv A hA i₀ j₀ ha hα, Matrix.det_one]

private lemma pivotPhi_mulVec (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (v : Fin n → ZMod 5) (k : Fin n) :
    (pivotPhi A i₀ j₀).mulVec v k = if k = i₀ then A.mulVec v j₀ else v k := by
  simp only [Matrix.mulVec, dotProduct, pivotPhi]
  by_cases hk : k = i₀
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk
      have : (if k = x then (1 : ZMod 5) else 0) = 0 := if_neg (Ne.symm hxk)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ k) h

private lemma pivotPsi_mulVec (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (v : Fin n → ZMod 5) (k : Fin n) :
    (pivotPsi A i₀ j₀).mulVec v k = if k = j₀ then v i₀ else A.mulVec v k := by
  simp only [Matrix.mulVec, dotProduct, pivotPsi]
  by_cases hk : k = j₀
  · subst hk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro x _ hxi; simp [hxi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · simp [hk]

private lemma pivotB_mulVec_u (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (ha : A j₀ i₀ ≠ 0) (v : Fin n → ZMod 5) :
    (pivotB A i₀ j₀).mulVec ((pivotPhi A i₀ j₀).mulVec v) = (pivotPsi A i₀ j₀).mulVec v := by
  rw [pivotB, Matrix.mulVec_mulVec, Matrix.mul_assoc, pivotPhiInv_mul_pivotPhi A i₀ j₀ ha,
    Matrix.mul_one]

private lemma pivotB_lift (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (ha : A j₀ i₀ ≠ 0) :
    HasNZ (pivotB A i₀ j₀) → HasNZ A := by
  rintro ⟨x', y', hx', hy', hxy⟩
  let x := (pivotPhiInv A i₀ j₀).mulVec x'
  let y := A.mulVec x
  have hphix : (pivotPhi A i₀ j₀).mulVec x = x' := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, pivotPhi_mul_pivotPhiInv A i₀ j₀ ha, Matrix.one_mulVec]
  have hpsix : (pivotPsi A i₀ j₀).mulVec x = y' := by
    rw [← hxy, ← hphix, pivotB_mulVec_u A i₀ j₀ ha x]
  refine ⟨x, y, ?_, ?_, rfl⟩
  · intro k
    by_cases hk : k = i₀
    · subst hk
      have := congrFun hpsix j₀
      rw [pivotPsi_mulVec] at this
      simp only [↓reduceIte] at this
      rw [this]; exact hy' j₀
    · have := congrFun hphix k
      rw [pivotPhi_mulVec] at this
      simp only [hk, ↓reduceIte] at this
      rw [this]; exact hx' k
  · intro k
    by_cases hk : k = j₀
    · subst hk
      have := congrFun hphix i₀
      rw [pivotPhi_mulVec] at this
      simp only [↓reduceIte] at this
      dsimp only [y]
      rw [this]; exact hx' i₀
    · have := congrFun hpsix k
      rw [pivotPsi_mulVec] at this
      simp only [hk, ↓reduceIte] at this
      dsimp only [y]
      rw [this]; exact hy' k

private lemma pivotB_apply_ne_row (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ r c : Fin n)
    (hr : r ≠ j₀) :
    pivotB A i₀ j₀ r c =
      if c = i₀ then (A j₀ i₀)⁻¹ * A r i₀ else A r c - (A j₀ i₀)⁻¹ * A r i₀ * A j₀ c := by
  simp only [pivotB, Matrix.mul_apply, pivotPsi, pivotPhiInv, hr, ↓reduceIte]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  by_cases hc : c = i₀
  · subst hc
    simp only [↓reduceIte]
    have h0 : ∑ x ∈ Finset.univ.erase c,
        A r x * (if x = c then (A j₀ c)⁻¹ else if x = c then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
      simp [hxc]
    rw [h0, add_zero, mul_comm]
  · simp only [hc, ↓reduceIte]
    have hsub : ∑ x ∈ Finset.univ.erase i₀,
        A r x * (if x = i₀ then -(A j₀ i₀)⁻¹ * A j₀ c else if x = c then 1 else 0) =
        A r c := by
      rw [Finset.sum_eq_single c]
      · simp [hc]
      · intro x hx hxc
        have hxi : x ≠ i₀ := (Finset.mem_erase.mp hx).1
        simp [hxi, hxc]
      · intro hc_not
        exact absurd (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩) hc_not
    rw [hsub]
    ring

private lemma pivotB_apply_row_j₀ (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ c : Fin n) :
    pivotB A i₀ j₀ j₀ c =
      if c = i₀ then (A j₀ i₀)⁻¹ else -(A j₀ i₀)⁻¹ * A j₀ c := by
  simp only [pivotB, Matrix.mul_apply, pivotPsi, pivotPhiInv, ↓reduceIte]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro x _ hxi; simp [hxi]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma supp_pivot_u (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (v : Fin n → ZMod 5) (hi : v i₀ = 0) (hj : A.mulVec v j₀ ≠ 0) :
    (supp ((pivotPhi A i₀ j₀).mulVec v)).card = (supp v).card + 1 := by
  have heq : supp ((pivotPhi A i₀ j₀).mulVec v) = insert i₀ (supp v) := by
    ext k
    simp only [mem_supp, Finset.mem_insert, pivotPhi_mulVec]
    by_cases hk : k = i₀
    · subst hk; simp [hj]
    · simp [hk]
  have hnot : i₀ ∉ supp v := by simp [mem_supp, hi]
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma supp_pivot_Bu (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (ha : A j₀ i₀ ≠ 0) (v : Fin n → ZMod 5) (hi : v i₀ = 0) (hj : A.mulVec v j₀ ≠ 0) :
    (supp ((pivotB A i₀ j₀).mulVec ((pivotPhi A i₀ j₀).mulVec v))).card =
      (supp (A.mulVec v)).card - 1 := by
  rw [pivotB_mulVec_u A i₀ j₀ ha v]
  have heq : supp ((pivotPsi A i₀ j₀).mulVec v) = (supp (A.mulVec v)).erase j₀ := by
    ext k
    simp only [mem_supp, Finset.mem_erase, pivotPsi_mulVec]
    by_cases hk : k = j₀
    · subst hk; simp [hi]
    · simp [hk]
  have hmem : j₀ ∈ supp (A.mulVec v) := mem_supp.mpr hj
  rw [heq, Finset.card_erase_of_mem hmem]

private lemma supp_pivot_same (A : Matrix (Fin n) (Fin n) (ZMod 5)) (i₀ j₀ : Fin n)
    (ha : A j₀ i₀ ≠ 0) (v : Fin n → ZMod 5) (hi : v i₀ ≠ 0) (hj : A.mulVec v j₀ ≠ 0) :
    supp ((pivotPhi A i₀ j₀).mulVec v) = supp v ∧
    supp ((pivotB A i₀ j₀).mulVec ((pivotPhi A i₀ j₀).mulVec v)) = supp (A.mulVec v) := by
  rw [pivotB_mulVec_u A i₀ j₀ ha v]
  constructor
  · ext k
    simp only [mem_supp, pivotPhi_mulVec]
    by_cases hk : k = i₀
    · subst hk; simp [hi, hj]
    · simp [hk]
  · ext k
    simp only [mem_supp, pivotPsi_mulVec]
    by_cases hk : k = j₀
    · subst hk; simp [hi, hj]
    · simp [hk]

/-! ### Case (2, 5) → (3, 4) -/

private lemma exists_outside_pivot_of_sum_ne_one (A : Matrix (Fin n) (Fin n) (ZMod 5))
    (hA : IsUnit A.det) (S : Finset (Fin n)) (j : Fin n)
    (hne : ∑ i ∈ S, A j i * A⁻¹ i j ≠ 1) :
    ∃ i : Fin n, i ∉ S ∧ A j i ≠ 0 ∧ A⁻¹ i j ≠ 0 := by
  have h1 : ∑ i : Fin n, A j i * A⁻¹ i j = 1 := by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv A hA) j) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hsplit := Finset.sum_add_sum_compl S (fun i => A j i * A⁻¹ i j)
  rw [h1] at hsplit
  have hcompl : ∑ i ∈ Sᶜ, A j i * A⁻¹ i j ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hsplit
    exact hne hsplit
  obtain ⟨i, hi, hiz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcompl
  exact ⟨i, Finset.mem_compl.mp hi, left_ne_zero_of_mul hiz, right_ne_zero_of_mul hiz⟩

private lemma two_five_minor_identity {p0 q0 r0 t0 p1 q1 r1 t1 : ZMod 5}
    (h0 : p0 * r0 + q0 * t0 = 1) (h1 : p1 * r1 + q1 * t1 = 1)
    (hp0 : p0 ≠ 0) (hr0 : r0 ≠ 0) :
    let x0 := p0 * r0
    let x1 := p1 * r1
    let B1s1 := p0⁻¹ * p1
    let Bi1s1 := -r0⁻¹ * r1
    let B1s2 := q1 - p0⁻¹ * p1 * q0
    let Bi1s2 := t1 - r0⁻¹ * t0 * r1
    x0 * (1 - (B1s1 * Bi1s1 + B1s2 * Bi1s2)) =
      x0 + x1 - (p0 * q1 - p1 * q0) * (r0 * t1 - r1 * t0) := by
  dsimp only
  have hy0 : q0 * t0 = 1 - p0 * r0 := by linear_combination h0
  have hy1 : q1 * t1 = 1 - p1 * r1 := by linear_combination h1
  have hinv : p0 * p0⁻¹ = 1 := z5_mul_inv hp0
  have hinv' : r0 * r0⁻¹ = 1 := z5_mul_inv hr0
  calc (p0 * r0) * (1 - ((p0⁻¹ * p1) * (-r0⁻¹ * r1) +
        (q1 - p0⁻¹ * p1 * q0) * (t1 - r0⁻¹ * t0 * r1)))
      = p0 * r0 + (p0 * p0⁻¹) * (r0 * r0⁻¹) * (p1 * r1)
        - (p0 * r0) * (q1 * t1)
        + (r0 * r0⁻¹) * (p0 * q1 * t0 * r1)
        + (p0 * p0⁻¹) * (r0 * p1 * q0 * t1)
        - (p0 * p0⁻¹) * (r0 * r0⁻¹) * (p1 * r1) * (q0 * t0) := by ring
    _ = p0 * r0 + p1 * r1 - (p0 * r0) * (1 - p1 * r1)
        + p0 * q1 * t0 * r1 + r0 * p1 * q0 * t1
        - (p1 * r1) * (1 - p0 * r0) := by rw [hinv, hinv', hy0, hy1]; ring
    _ = p0 * r0 + p1 * r1 - (p0 * q1 - p1 * q0) * (r0 * t1 - r1 * t0) := by
        linear_combination p0 * r0 * hy1 + p1 * r1 * hy0

private lemma case_two_five (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (v : Fin n → ZMod 5) (hS : (supp v).card = 2) (hT : (supp (A.mulVec v)).card = 5) :
    ∃ B : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit B.det ∧ ∃ u : Fin n → ZMod 5,
      (supp u).card = 3 ∧ (supp (B.mulVec u)).card = 4 ∧ (HasNZ B → HasNZ A) := by
  set S := supp v
  set T := supp (A.mulVec v)
  by_cases hdir : ∃ i : Fin n, i ∉ S ∧ ∃ j ∈ T, A j i ≠ 0 ∧ A⁻¹ i j ≠ 0
  · obtain ⟨i, hi, j, hj, ha, hα⟩ := hdir
    have hvi : v i = 0 := by by_contra h; exact hi (mem_supp.mpr h)
    have hAvj : A.mulVec v j ≠ 0 := mem_supp.mp hj
    refine ⟨pivotB A i j, pivotB_isUnit_det A hA i j ha hα, (pivotPhi A i j).mulVec v, ?_, ?_,
      pivotB_lift A i j ha⟩
    · rw [supp_pivot_u A i j v hvi hAvj]; dsimp only [S] at hS; omega
    · rw [supp_pivot_Bu A i j ha v hvi hAvj]; dsimp only [T] at hT; omega
  push Not at hdir
  obtain ⟨s₁, s₂, hs_ne, hS_eq⟩ := Finset.card_eq_two.mp hS
  have hs₁ : s₁ ∈ S := hS_eq ▸ Finset.mem_insert_self s₁ {s₂}
  have hs₂ : s₂ ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
  have hsum1 : ∀ j ∈ T, A j s₁ * A⁻¹ s₁ j + A j s₂ * A⁻¹ s₂ j = 1 := by
    intro j hj
    have hall : ∑ i : Fin n, A j i * A⁻¹ i j = 1 := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv A hA) j) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hsplit := Finset.sum_add_sum_compl S (fun i => A j i * A⁻¹ i j)
    have hzero : ∑ i ∈ Sᶜ, A j i * A⁻¹ i j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases ha : A j i = 0
      · simp [ha]
      · simp [hdir i (Finset.mem_compl.mp hi) j hj ha]
    rw [hzero, add_zero, hall] at hsplit
    rw [hS_eq, Finset.sum_pair hs_ne] at hsplit
    exact hsplit
  let x : Fin n → ZMod 5 := fun j => A j s₁ * A⁻¹ s₁ j
  let y : Fin n → ZMod 5 := fun j => A j s₂ * A⁻¹ s₂ j
  let Δ : Fin n → Fin n → ZMod 5 := fun j₀ j =>
    (A j₀ s₁ * A j s₂ - A j s₁ * A j₀ s₂) * (A⁻¹ s₁ j₀ * A⁻¹ s₂ j - A⁻¹ s₁ j * A⁻¹ s₂ j₀)
  -- Helper: if pivoting on (s, j₀) unlocks a pivot in Sᶜ × T, we are done
  have htry : ∀ (s : Fin n) (hs : s ∈ S) (j₀ : Fin n) (hj₀ : j₀ ∈ T),
      A j₀ s ≠ 0 → A⁻¹ s j₀ ≠ 0 →
      (∃ j ∈ T, ∑ i ∈ S, pivotB A s j₀ j i * (pivotB A s j₀)⁻¹ i j ≠ 1) →
      ∃ B : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit B.det ∧ ∃ u : Fin n → ZMod 5,
        (supp u).card = 3 ∧ (supp (B.mulVec u)).card = 4 ∧ (HasNZ B → HasNZ A) := by
    intro s hs j₀ hj₀ ha hα ⟨j, hj, hne⟩
    set B₀ := pivotB A s j₀
    set u₀ := (pivotPhi A s j₀).mulVec v
    have hB₀ : IsUnit B₀.det := pivotB_isUnit_det A hA s j₀ ha hα
    have hsame := supp_pivot_same A s j₀ ha v (mem_supp.mp hs) (mem_supp.mp hj₀)
    obtain ⟨i, hiS, hBji, hBij⟩ := exists_outside_pivot_of_sum_ne_one B₀ hB₀ S j hne
    have hui : u₀ i = 0 := by
      by_contra h
      have hm : i ∈ supp u₀ := mem_supp.mpr h
      rw [hsame.1] at hm
      exact hiS hm
    have hBuj : B₀.mulVec u₀ j ≠ 0 := by
      have hm : j ∈ supp (B₀.mulVec u₀) := by rw [hsame.2]; exact hj
      exact mem_supp.mp hm
    refine ⟨pivotB B₀ i j, pivotB_isUnit_det B₀ hB₀ i j hBji hBij,
      (pivotPhi B₀ i j).mulVec u₀, ?_, ?_, fun h => pivotB_lift A s j₀ ha (pivotB_lift B₀ i j hBji h)⟩
    · rw [supp_pivot_u B₀ i j u₀ hui hBuj, hsame.1]; dsimp only [S] at hS; omega
    · rw [supp_pivot_Bu B₀ i j hBji u₀ hui hBuj, hsame.2]; dsimp only [T] at hT; omega
  by_cases hwin1 : ∃ j₀ ∈ T, A j₀ s₁ ≠ 0 ∧ A⁻¹ s₁ j₀ ≠ 0 ∧
      ∃ j ∈ T, ∑ i ∈ S, pivotB A s₁ j₀ j i * (pivotB A s₁ j₀)⁻¹ i j ≠ 1
  · obtain ⟨j₀, hj₀, ha, hα, hex⟩ := hwin1
    exact htry s₁ hs₁ j₀ hj₀ ha hα hex
  by_cases hwin2 : ∃ j₀ ∈ T, A j₀ s₂ ≠ 0 ∧ A⁻¹ s₂ j₀ ≠ 0 ∧
      ∃ j ∈ T, ∑ i ∈ S, pivotB A s₂ j₀ j i * (pivotB A s₂ j₀)⁻¹ i j ≠ 1
  · obtain ⟨j₀, hj₀, ha, hα, hex⟩ := hwin2
    exact htry s₂ hs₂ j₀ hj₀ ha hα hex
  exfalso
  push Not at hwin1 hwin2
  have hΔ1 : ∀ j₀ ∈ T, ∀ j ∈ T, j ≠ j₀ → x j₀ ≠ 0 → Δ j₀ j = x j₀ + x j := by
    intro j₀ hj₀ j hj hjne hx0
    have ha : A j₀ s₁ ≠ 0 := left_ne_zero_of_mul hx0
    have hα : A⁻¹ s₁ j₀ ≠ 0 := right_ne_zero_of_mul hx0
    have heq1 := hwin1 j₀ hj₀ ha hα j hj
    rw [hS_eq, Finset.sum_pair hs_ne, pivotB_inv_eq A hA s₁ j₀ ha hα] at heq1
    rw [pivotB_apply_ne_row A s₁ j₀ j s₁ hjne, pivotB_apply_ne_row A s₁ j₀ j s₂ hjne,
      pivotB_apply_row_j₀ A⁻¹ j₀ s₁ j, pivotB_apply_ne_row A⁻¹ j₀ s₁ s₂ j hs_ne.symm] at heq1
    simp only [↓reduceIte, hs_ne.symm, hjne] at heq1
    have hid := two_five_minor_identity (hsum1 j₀ hj₀) (hsum1 j hj) ha hα
    dsimp only at hid
    have hzero : x j₀ * (1 - (A j₀ s₁)⁻¹ * A j s₁ * (-(A⁻¹ s₁ j₀)⁻¹ * A⁻¹ s₁ j) -
        (A j s₂ - (A j₀ s₁)⁻¹ * A j s₁ * A j₀ s₂) *
          (A⁻¹ s₂ j - (A⁻¹ s₁ j₀)⁻¹ * A⁻¹ s₂ j₀ * A⁻¹ s₁ j)) = 0 := by
      have : (A j₀ s₁)⁻¹ * A j s₁ * (-(A⁻¹ s₁ j₀)⁻¹ * A⁻¹ s₁ j) +
          (A j s₂ - (A j₀ s₁)⁻¹ * A j s₁ * A j₀ s₂) *
            (A⁻¹ s₂ j - (A⁻¹ s₁ j₀)⁻¹ * A⁻¹ s₂ j₀ * A⁻¹ s₁ j) = 1 := by
        convert heq1 using 1
      linear_combination -x j₀ * this
    have : x j₀ + x j - Δ j₀ j = 0 := by
      dsimp only [x, Δ]
      rw [← hid]
      linear_combination hzero
    linear_combination -this
  have hΔ2 : ∀ j₀ ∈ T, ∀ j ∈ T, j ≠ j₀ → y j₀ ≠ 0 → Δ j₀ j = y j₀ + y j := by
    intro j₀ hj₀ j hj hjne hy0
    have ha : A j₀ s₂ ≠ 0 := left_ne_zero_of_mul hy0
    have hα : A⁻¹ s₂ j₀ ≠ 0 := right_ne_zero_of_mul hy0
    have heq1 := hwin2 j₀ hj₀ ha hα j hj
    rw [hS_eq, Finset.sum_pair hs_ne, pivotB_inv_eq A hA s₂ j₀ ha hα] at heq1
    rw [pivotB_apply_ne_row A s₂ j₀ j s₁ hjne, pivotB_apply_ne_row A s₂ j₀ j s₂ hjne,
      pivotB_apply_ne_row A⁻¹ j₀ s₂ s₁ j hs_ne, pivotB_apply_row_j₀ A⁻¹ j₀ s₂ j] at heq1
    simp only [↓reduceIte, hs_ne, hjne] at heq1
    have h0' : A j₀ s₂ * A⁻¹ s₂ j₀ + A j₀ s₁ * A⁻¹ s₁ j₀ = 1 := by
      linear_combination hsum1 j₀ hj₀
    have h1' : A j s₂ * A⁻¹ s₂ j + A j s₁ * A⁻¹ s₁ j = 1 := by
      linear_combination hsum1 j hj
    have hid := two_five_minor_identity h0' h1' ha hα
    dsimp only at hid
    have hzero : y j₀ * (1 - ((A j₀ s₂)⁻¹ * A j s₂ * (-(A⁻¹ s₂ j₀)⁻¹ * A⁻¹ s₂ j) +
        (A j s₁ - (A j₀ s₂)⁻¹ * A j s₂ * A j₀ s₁) *
          (A⁻¹ s₁ j - (A⁻¹ s₂ j₀)⁻¹ * A⁻¹ s₁ j₀ * A⁻¹ s₂ j))) = 0 := by
      have : (A j₀ s₂)⁻¹ * A j s₂ * (-(A⁻¹ s₂ j₀)⁻¹ * A⁻¹ s₂ j) +
          (A j s₁ - (A j₀ s₂)⁻¹ * A j s₂ * A j₀ s₁) *
            (A⁻¹ s₁ j - (A⁻¹ s₂ j₀)⁻¹ * A⁻¹ s₁ j₀ * A⁻¹ s₂ j) = 1 := by
        linear_combination heq1
      linear_combination -y j₀ * this
    have hΔ_eq : (A j₀ s₂ * A j s₁ - A j s₂ * A j₀ s₁) *
        (A⁻¹ s₂ j₀ * A⁻¹ s₁ j - A⁻¹ s₂ j * A⁻¹ s₁ j₀) = Δ j₀ j := by
      dsimp only [Δ]; ring
    rw [hΔ_eq] at hid
    have : y j₀ + y j - Δ j₀ j = 0 := by
      dsimp only [y]
      rw [← hid]
      exact hzero
    linear_combination -this
  -- Case split: either some j₀ ∈ T has x j₀ ∉ {0, 1}, or all j ∈ T have x j ∈ {0, 1}
  by_cases hmid : ∃ j₀ ∈ T, x j₀ ≠ 0 ∧ x j₀ ≠ 1
  · obtain ⟨j₀, hj₀, hx0, hx1⟩ := hmid
    have hy0 : y j₀ ≠ 0 := by
      intro hyz
      have hxy := hsum1 j₀ hj₀
      change x j₀ + y j₀ = 1 at hxy
      rw [hyz, add_zero] at hxy
      exact hx1 hxy
    have hall_other : ∀ j ∈ T, j ≠ j₀ → x j = 1 - x j₀ := by
      intro j hj hjne
      have h1 := hΔ1 j₀ hj₀ j hj hjne hx0
      have h2 := hΔ2 j₀ hj₀ j hj hjne hy0
      have hxy0 : x j₀ + y j₀ = 1 := hsum1 j₀ hj₀
      have hxyj : x j + y j = 1 := hsum1 j hj
      have h2x : (2 : ZMod 5) * (x j₀ + x j) = 2 := by
        linear_combination h1.symm + h2 + hxy0 + hxyj
      have hinv2 : (3 : ZMod 5) * 2 = 1 := by decide
      have hsum : x j₀ + x j = 1 := by
        have := congrArg ((3 : ZMod 5) * ·) h2x
        linear_combination this - (x j₀ + x j - 1) * hinv2
      linear_combination hsum
    have hT_er : 2 ≤ (T.erase j₀).card := by
      rw [Finset.card_erase_of_mem hj₀, hT]; omega
    obtain ⟨j₁, hj₁_er, j₂, hj₂_er, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.erase j₀).card)
    have hj₁ : j₁ ∈ T := Finset.mem_of_mem_erase hj₁_er
    have hj₂ : j₂ ∈ T := Finset.mem_of_mem_erase hj₂_er
    have hj₁0 : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁_er).1
    have hj₂0 : j₂ ≠ j₀ := (Finset.mem_erase.mp hj₂_er).1
    have hx_j1 : x j₁ = 1 - x j₀ := hall_other j₁ hj₁ hj₁0
    have hx_j2 : x j₂ = 1 - x j₀ := hall_other j₂ hj₂ hj₂0
    have hx_j1_0 : x j₁ ≠ 0 := by rw [hx_j1]; intro h; exact hx1 (by linear_combination -h)
    have hy_j1_0 : y j₁ ≠ 0 := by
      intro h
      have hxy := hsum1 j₁ hj₁
      change x j₁ + y j₁ = 1 at hxy
      rw [h, add_zero, hx_j1] at hxy
      exact hx0 (by linear_combination -hxy)
    have h12_1 := hΔ1 j₁ hj₁ j₂ hj₂ hj12.symm hx_j1_0
    have h12_2 := hΔ2 j₁ hj₁ j₂ hj₂ hj12.symm hy_j1_0
    have hxy1 : x j₁ + y j₁ = 1 := hsum1 j₁ hj₁
    have hxy2 : x j₂ + y j₂ = 1 := hsum1 j₂ hj₂
    have h2x12 : (2 : ZMod 5) * (x j₁ + x j₂) = 2 := by
      linear_combination h12_1.symm + h12_2 + hxy1 + hxy2
    have hinv2 : (3 : ZMod 5) * 2 = 1 := by decide
    have hx12 : x j₁ + x j₂ = 1 := by
      have := congrArg ((3 : ZMod 5) * ·) h2x12
      linear_combination this - (x j₁ + x j₂ - 1) * hinv2
    have hx0_eq : x j₀ = 3 := by
      have h4 : (2 : ZMod 5) * x j₀ = 1 := by linear_combination -hx12 + hx_j1 + hx_j2
      have := congrArg ((3 : ZMod 5) * ·) h4
      linear_combination this - x j₀ * hinv2
    have hall_3 : ∀ j ∈ T, x j = 3 ∧ y j = 3 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      intro j hj
      by_cases hj0 : j = j₀
      · subst hj0
        have hxy := hsum1 j hj; change x j + y j = 1 at hxy
        exact ⟨hx0_eq, by linear_combination hxy - hx0_eq - h5⟩
      · have hxj : x j = 3 := by
          have := hall_other j hj hj0
          rw [hx0_eq] at this; exact this.trans (by decide)
        have hxy := hsum1 j hj; change x j + y j = 1 at hxy
        exact ⟨hxj, by linear_combination hxy - hxj - h5⟩
    -- Pigeonhole: 5 elements of T map to 4 nonzero slopes A j s₂ * (A j s₁)⁻¹ ∈ (ZMod 5)ˣ
    let slope : {j // j ∈ T} → {z : ZMod 5 // z ≠ 0} := fun j =>
      ⟨A j.1 s₂ * (A j.1 s₁)⁻¹, z5_mul_ne_zero
        (left_ne_zero_of_mul (show A j.1 s₂ * A⁻¹ s₂ j.1 ≠ 0 by
          rw [show A j.1 s₂ * A⁻¹ s₂ j.1 = y j.1 from rfl, (hall_3 j.1 j.2).2]; decide))
        (z5_inv_ne_zero (left_ne_zero_of_mul (show A j.1 s₁ * A⁻¹ s₁ j.1 ≠ 0 by
          rw [show A j.1 s₁ * A⁻¹ s₁ j.1 = x j.1 from rfl, (hall_3 j.1 j.2).1]; decide)))⟩
    have hcard_lt : Fintype.card {z : ZMod 5 // z ≠ 0} < Fintype.card {j // j ∈ T} := by
      rw [Fintype.card_coe, hT]
      have h4 : Fintype.card {z : ZMod 5 // z ≠ 0} = 4 := by decide
      omega
    obtain ⟨a, b, hab, hslope⟩ := Fintype.exists_ne_map_eq_of_card_lt slope hcard_lt
    have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hpa : A a.1 s₁ ≠ 0 := left_ne_zero_of_mul (by
      rw [show A a.1 s₁ * A⁻¹ s₁ a.1 = x a.1 from rfl, (hall_3 a.1 a.2).1]; decide)
    have hpb : A b.1 s₁ ≠ 0 := left_ne_zero_of_mul (by
      rw [show A b.1 s₁ * A⁻¹ s₁ b.1 = x b.1 from rfl, (hall_3 b.1 b.2).1]; decide)
    have hseq : A a.1 s₂ * (A a.1 s₁)⁻¹ = A b.1 s₂ * (A b.1 s₁)⁻¹ := congrArg Subtype.val hslope
    have hdet0 : A a.1 s₁ * A b.1 s₂ - A b.1 s₁ * A a.1 s₂ = 0 := by
      have h1 := congrArg (fun z => A a.1 s₁ * A b.1 s₁ * z) hseq
      have hia : A a.1 s₁ * (A a.1 s₁)⁻¹ = 1 := z5_mul_inv hpa
      have hib : A b.1 s₁ * (A b.1 s₁)⁻¹ = 1 := z5_mul_inv hpb
      have hL : A a.1 s₁ * A b.1 s₁ * (A a.1 s₂ * (A a.1 s₁)⁻¹) = A b.1 s₁ * A a.1 s₂ := by
        calc A a.1 s₁ * A b.1 s₁ * (A a.1 s₂ * (A a.1 s₁)⁻¹)
            = (A a.1 s₁ * (A a.1 s₁)⁻¹) * (A b.1 s₁ * A a.1 s₂) := by ring
          _ = A b.1 s₁ * A a.1 s₂ := by rw [hia, one_mul]
      have hR : A a.1 s₁ * A b.1 s₁ * (A b.1 s₂ * (A b.1 s₁)⁻¹) = A a.1 s₁ * A b.1 s₂ := by
        calc A a.1 s₁ * A b.1 s₁ * (A b.1 s₂ * (A b.1 s₁)⁻¹)
            = (A b.1 s₁ * (A b.1 s₁)⁻¹) * (A a.1 s₁ * A b.1 s₂) := by ring
          _ = A a.1 s₁ * A b.1 s₂ := by rw [hib, one_mul]
      rw [hL, hR] at h1
      linear_combination -h1
    have hΔ0 : Δ a.1 b.1 = 0 := by dsimp only [Δ]; rw [hdet0, zero_mul]
    have hΔ1' := hΔ1 a.1 a.2 b.1 b.2 hab_val.symm (by rw [(hall_3 a.1 a.2).1]; decide)
    rw [hΔ0, (hall_3 a.1 a.2).1, (hall_3 b.1 b.2).1] at hΔ1'
    exact absurd hΔ1' (by decide)
  · -- Case B: every j ∈ T has x j = 0 ∨ x j = 1
    push Not at hmid
    set T1 := T.filter (fun j => x j = 1)
    set T0 := T.filter (fun j => x j = 0)
    have hT_sub : T ⊆ T1 ∪ T0 := by
      intro j hj
      by_cases hx0 : x j = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hx0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hmid j hj hx0⟩)
    have hcard_sum : 5 ≤ T1.card + T0.card := by
      have h1 := Finset.card_le_card hT_sub
      have h2 := Finset.card_union_le T1 T0
      omega
    by_cases hT1 : 3 ≤ T1.card
    · let tag : {j // j ∈ T1} → Bool := fun j => decide (A j.1 s₂ = 0)
      have hlt : Fintype.card Bool < Fintype.card {j // j ∈ T1} := by
        rw [Fintype.card_coe, Fintype.card_bool]; omega
      obtain ⟨a, b, hab, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt tag hlt
      have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have haT : a.1 ∈ T := (Finset.mem_filter.mp a.2).1
      have hbT : b.1 ∈ T := (Finset.mem_filter.mp b.2).1
      have hxa : x a.1 = 1 := (Finset.mem_filter.mp a.2).2
      have hxb : x b.1 = 1 := (Finset.mem_filter.mp b.2).2
      have hya : y a.1 = 0 := by
        have hxy := hsum1 a.1 haT; change x a.1 + y a.1 = 1 at hxy
        linear_combination hxy - hxa
      have hyb : y b.1 = 0 := by
        have hxy := hsum1 b.1 hbT; change x b.1 + y b.1 = 1 at hxy
        linear_combination hxy - hxb
      have hΔ0 : Δ a.1 b.1 = 0 := by
        dsimp only [tag] at htag
        by_cases hqa : A a.1 s₂ = 0
        · have hqb : A b.1 s₂ = 0 := by
            have : decide (A b.1 s₂ = 0) = true := htag.symm.trans (decide_eq_true hqa)
            exact of_decide_eq_true this
          dsimp only [Δ]; rw [hqa, hqb]; ring
        · have hqb : A b.1 s₂ ≠ 0 := by
            intro h
            have : decide (A a.1 s₂ = 0) = true := htag.trans (decide_eq_true h)
            exact hqa (of_decide_eq_true this)
          have hta : A⁻¹ s₂ a.1 = 0 := (z5_mul_eq_zero hya).resolve_left hqa
          have htb : A⁻¹ s₂ b.1 = 0 := (z5_mul_eq_zero hyb).resolve_left hqb
          dsimp only [Δ]; rw [hta, htb]; ring
      have hΔ2' := hΔ1 a.1 haT b.1 hbT hab_val.symm (by rw [hxa]; decide)
      rw [hΔ0, hxa, hxb] at hΔ2'
      exact absurd hΔ2' (by decide)
    · have hT0 : 3 ≤ T0.card := by omega
      let tag : {j // j ∈ T0} → Bool := fun j => decide (A j.1 s₁ = 0)
      have hlt : Fintype.card Bool < Fintype.card {j // j ∈ T0} := by
        rw [Fintype.card_coe, Fintype.card_bool]; omega
      obtain ⟨a, b, hab, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt tag hlt
      have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have haT : a.1 ∈ T := (Finset.mem_filter.mp a.2).1
      have hbT : b.1 ∈ T := (Finset.mem_filter.mp b.2).1
      have hxa : x a.1 = 0 := (Finset.mem_filter.mp a.2).2
      have hxb : x b.1 = 0 := (Finset.mem_filter.mp b.2).2
      have hya : y a.1 = 1 := by
        have hxy := hsum1 a.1 haT; change x a.1 + y a.1 = 1 at hxy
        linear_combination hxy - hxa
      have hyb : y b.1 = 1 := by
        have hxy := hsum1 b.1 hbT; change x b.1 + y b.1 = 1 at hxy
        linear_combination hxy - hxb
      have hΔ0 : Δ a.1 b.1 = 0 := by
        dsimp only [tag] at htag
        by_cases hpa : A a.1 s₁ = 0
        · have hpb : A b.1 s₁ = 0 := by
            have : decide (A b.1 s₁ = 0) = true := htag.symm.trans (decide_eq_true hpa)
            exact of_decide_eq_true this
          dsimp only [Δ]; rw [hpa, hpb]; ring
        · have hpb : A b.1 s₁ ≠ 0 := by
            intro h
            have : decide (A a.1 s₁ = 0) = true := htag.trans (decide_eq_true h)
            exact hpa (of_decide_eq_true this)
          have hra : A⁻¹ s₁ a.1 = 0 := (z5_mul_eq_zero hxa).resolve_left hpa
          have hrb : A⁻¹ s₁ b.1 = 0 := (z5_mul_eq_zero hxb).resolve_left hpb
          dsimp only [Δ]; rw [hra, hrb]; ring
      have hΔ2' := hΔ2 a.1 haT b.1 hbT hab_val.symm (by rw [hya]; decide)
      rw [hΔ0, hya, hyb] at hΔ2'
      exact absurd hΔ2' (by decide)

/-! ### Case (1, 6) → (2, 5) -/

private lemma case_one_six (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (v : Fin n → ZMod 5) (hS : (supp v).card = 1) (hT : (supp (A.mulVec v)).card = 6) :
    ∃ B : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit B.det ∧ ∃ u : Fin n → ZMod 5,
      (supp u).card = 3 ∧ (supp (B.mulVec u)).card = 4 ∧ (HasNZ B → HasNZ A) := by
  set S := supp v
  set T := supp (A.mulVec v)
  by_cases hdir : ∃ i : Fin n, i ∉ S ∧ ∃ j ∈ T, A j i ≠ 0 ∧ A⁻¹ i j ≠ 0
  · obtain ⟨i, hi, j, hj, ha, hα⟩ := hdir
    have hvi : v i = 0 := by by_contra h; exact hi (mem_supp.mpr h)
    have hAvj : A.mulVec v j ≠ 0 := mem_supp.mp hj
    obtain ⟨B, hB, u, hSu, hTu, hlift⟩ :=
      case_two_five (pivotB A i j) (pivotB_isUnit_det A hA i j ha hα) ((pivotPhi A i j).mulVec v)
        (by rw [supp_pivot_u A i j v hvi hAvj]; dsimp only [S] at hS; omega)
        (by rw [supp_pivot_Bu A i j ha v hvi hAvj]; dsimp only [T] at hT; omega)
    exact ⟨B, hB, u, hSu, hTu, fun h => pivotB_lift A i j ha (hlift h)⟩
  push Not at hdir
  obtain ⟨s, hS_eq⟩ := Finset.card_eq_one.mp hS
  have hs : s ∈ S := hS_eq ▸ Finset.mem_singleton_self s
  have hprod1 : ∀ j ∈ T, A j s * A⁻¹ s j = 1 := by
    intro j hj
    have hall : ∑ i : Fin n, A j i * A⁻¹ i j = 1 := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv A hA) j) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hsplit := Finset.sum_add_sum_compl S (fun i => A j i * A⁻¹ i j)
    have hzero : ∑ i ∈ Sᶜ, A j i * A⁻¹ i j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases ha : A j i = 0
      · simp [ha]
      · simp [hdir i (Finset.mem_compl.mp hi) j hj ha]
    rw [hzero, add_zero, hall, hS_eq, Finset.sum_singleton] at hsplit
    exact hsplit
  obtain ⟨j₀, hj₀, j₁, hj₁, hj01⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have h01 := hprod1 j₀ hj₀
  have h11 := hprod1 j₁ hj₁
  have ha : A j₀ s ≠ 0 := left_ne_zero_of_mul (by rw [h01]; decide)
  have hα : A⁻¹ s j₀ ≠ 0 := right_ne_zero_of_mul (by rw [h01]; decide)
  set B₀ := pivotB A s j₀
  set u₀ := (pivotPhi A s j₀).mulVec v
  have hB₀ : IsUnit B₀.det := pivotB_isUnit_det A hA s j₀ ha hα
  have hsame := supp_pivot_same A s j₀ ha v (mem_supp.mp hs) (mem_supp.mp hj₀)
  have hne1 : ∑ i ∈ S, B₀ j₁ i * B₀⁻¹ i j₁ ≠ 1 := by
    rw [hS_eq, Finset.sum_singleton]
    dsimp only [B₀]
    rw [pivotB_inv_eq A hA s j₀ ha hα,
      pivotB_apply_ne_row A s j₀ j₁ s hj01.symm, pivotB_apply_row_j₀ A⁻¹ j₀ s j₁]
    simp only [↓reduceIte, hj01.symm]
    have hval : (A j₀ s)⁻¹ * A j₁ s * (-(A⁻¹ s j₀)⁻¹ * A⁻¹ s j₁) = -1 := by
      have h1 : (A j₀ s)⁻¹ * A j₁ s * (-(A⁻¹ s j₀)⁻¹ * A⁻¹ s j₁) =
          -((A j₀ s * A⁻¹ s j₀)⁻¹ * (A j₁ s * A⁻¹ s j₁)) := by
        rw [z5_mul_inv_rev]; ring
      rw [h1, h01, h11, z5_inv_one, mul_one]
    rw [hval]
    decide
  obtain ⟨i, hiS, hBji, hBij⟩ := exists_outside_pivot_of_sum_ne_one B₀ hB₀ S j₁ hne1
  have hui : u₀ i = 0 := by
    by_contra h
    have hm : i ∈ supp u₀ := mem_supp.mpr h
    rw [hsame.1] at hm
    exact hiS hm
  have hBuj : B₀.mulVec u₀ j₁ ≠ 0 := by
    have hm : j₁ ∈ supp (B₀.mulVec u₀) := by rw [hsame.2]; exact hj₁
    exact mem_supp.mp hm
  obtain ⟨B, hB, u, hSu, hTu, hlift⟩ :=
    case_two_five (pivotB B₀ i j₁) (pivotB_isUnit_det B₀ hB₀ i j₁ hBji hBij)
      ((pivotPhi B₀ i j₁).mulVec u₀)
      (by rw [supp_pivot_u B₀ i j₁ u₀ hui hBuj, hsame.1]; dsimp only [S] at hS; omega)
      (by rw [supp_pivot_Bu B₀ i j₁ hBji u₀ hui hBuj, hsame.2]; dsimp only [T] at hT; omega)
  exact ⟨B, hB, u, hSu, hTu, fun h => pivotB_lift A s j₀ ha (pivotB_lift B₀ i j₁ hBji (hlift h))⟩

private lemma rebalance_le_three (A : Matrix (Fin n) (Fin n) (ZMod 5)) (hA : IsUnit A.det)
    (v : Fin n → ZMod 5) (hsum : (supp v).card + (supp (A.mulVec v)).card = 7)
    (hle : (supp v).card ≤ 3) :
    ∃ B : Matrix (Fin n) (Fin n) (ZMod 5), IsUnit B.det ∧ ∃ u : Fin n → ZMod 5,
      (supp u).card = 3 ∧ (supp (B.mulVec u)).card = 4 ∧ (HasNZ B → HasNZ A) := by
  have hS_pos : 1 ≤ (supp v).card := by
    by_contra h0
    have hcard0 : (supp v).card = 0 := by omega
    have hv0 : v = 0 := by
      funext i
      by_contra hvi
      have : i ∈ supp v := mem_supp.mpr hvi
      rw [Finset.card_eq_zero.mp hcard0] at this
      exact Finset.notMem_empty i this
    have hAv0 : (supp (A.mulVec v)).card = 0 := by
      rw [hv0, Matrix.mulVec_zero]
      simp [supp]
    omega
  have hcases : (supp v).card = 1 ∨ (supp v).card = 2 ∨ (supp v).card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · exact case_one_six A hA v h1 (by omega)
  · exact case_two_five A hA v h2 (by omega)
  · exact ⟨A, hA, v, h3, by omega, id⟩

end LinearAlgebra

end OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance

theorem OMA.solution :
    OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n A hA v hsum
  change (OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.supp v).card +
    (OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.supp (A.mulVec v)).card = 7 at hsum
  by_cases hle : (OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.supp v).card ≤ 3
  · exact OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.rebalance_le_three
      A hA v hsum hle
  · obtain ⟨hAinv, hmul, hlift⟩ :=
      OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.invert_step A hA v
    have hsum' :
        (OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.supp (A.mulVec v)).card +
        (OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.supp
          (A⁻¹.mulVec (A.mulVec v))).card = 7 := by
      rw [hmul]; omega
    have hle' :
        (OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.supp (A.mulVec v)).card ≤ 3 := by
      omega
    obtain ⟨B, hB, u, hSu, hTu, hBlift⟩ :=
      OMA.P_opg_a_nowhere_zero_point_in_a_linear_mapping_rebalance.rebalance_le_three
        A⁻¹ hAinv (A.mulVec v) hsum' hle'
    exact ⟨B, hB, u, hSu, hTu, fun h => hlift (hBlift h)⟩
