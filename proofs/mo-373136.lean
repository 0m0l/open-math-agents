import OMAStatements.S_mo_373136
import Mathlib

/-!
Macdonald's hook-content identity, following @ivillar's proof in #74407.

Write `L_i = l i`, `C_j = conj l r j` and `h - c = (L_i - 2j - 1) + C_j`, `h + c = L_i + (C_j - 2i - 1)`.
Then `h^2 - c^2 = (L_i - 2j - 1)(L_i - 2i - 1) + (2 L_i - 2j - 1) C_j + C_j (C_j - 2i - 1)`.
The first term sums to `0` along each row (`Σ_{j < m} (m - 2j - 1) = 0`) and the third along each
column (the rows meeting column `j` are exactly `0, …, C_j - 1`, since `l` is antitone). Writing
`C_j = Σ_k [j < L_k]`, the middle term is `Σ_{i,k} Σ_{j < min(L_i, L_k)} (2 L_i - 2j - 1) =
Σ_{i,k} (2 L_i m - m^2)` with `m = min(L_i, L_k)`. Adding the two orders of the row pair
gives `2 L_i L_k`, twice the number of ordered pairs of cells in those rows.
-/

open Finset OMA.S_mo_373136

namespace OMA.MO373136Proof

theorem sum_gap (a : ℤ) (m : ℕ) :
    ∑ j ∈ range m, (a - 2 * j - 1) = a * m - (m : ℤ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem filter_lt_range (a b : ℕ) : (range a).filter (fun j => j < b) = range (min a b) := by
  ext j
  simp only [mem_filter, mem_range, lt_min_iff]

def pairWeight (a b : ℕ) : ℤ := 2 * (a : ℤ) * ((min a b : ℕ) : ℤ) - ((min a b : ℕ) : ℤ) ^ 2

theorem pair_symm (a b : ℕ) :
    pairWeight a b + pairWeight b a = 2 * ((a : ℤ) * b) := by
  unfold pairWeight
  rw [min_comm b a]
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

end OMA.MO373136Proof

open OMA.MO373136Proof in
theorem OMA.solution : type_of% @OMA.S_mo_373136.main := by
  intro r l hl _
  have hle : ∀ i, l i ≤ l 0 := fun i => hl (Nat.zero_le i)
  have hsum : ∀ i j, hook l r i j ^ 2 - content i j ^ 2 =
      ((l i : ℤ) - 2 * j - 1) * ((l i : ℤ) - 2 * i - 1) +
        (2 * (l i : ℤ) - 2 * j - 1) * (conj l r j : ℤ) +
        (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) := by
    intro i j
    unfold hook content
    ring
  have hA : ∑ i ∈ range r, ∑ j ∈ range (l i),
      ((l i : ℤ) - 2 * j - 1) * ((l i : ℤ) - 2 * i - 1) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [← sum_mul, sum_gap]
    ring
  -- Each column is an initial segment of the rows.
  have hT (j : ℕ) : (range r).filter (fun i => j < l i) = range (conj l r j) := by
    unfold conj
    set T := (range r).filter (fun i => j < l i)
    refine eq_of_subset_of_card_le ?_ (card_range T.card).le
    intro i hi
    rw [mem_range]
    have hsub : range (i + 1) ⊆ T := by
      intro k hk
      have hki := Nat.le_of_lt_succ (mem_range.mp hk)
      obtain ⟨hir, hji⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hki (mem_range.mp hir)),
        hji.trans_le (hl hki)⟩
    simpa using card_le_card hsub
  have hCz : ∑ i ∈ range r, ∑ j ∈ range (l i),
      (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) = 0 := by
    have pad (i : ℕ) (f : ℕ → ℤ) : ∑ j ∈ range (l i), f j =
        ∑ j ∈ range (l 0), if j < l i then f j else 0 := by
      rw [← sum_filter, filter_lt_range, min_eq_right (hle i)]
    rw [sum_congr rfl (fun i (_ : i ∈ range r) =>
      pad i (fun j => (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1))), sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_filter, hT, ← mul_sum, sum_gap]
    ring
  have hconj : ∀ j, (conj l r j : ℤ) = ∑ k ∈ range r, if j < l k then (1 : ℤ) else 0 := by
    intro j
    unfold conj
    rw [sum_boole]
  have hB : ∑ i ∈ range r, ∑ j ∈ range (l i), (2 * (l i : ℤ) - 2 * j - 1) * (conj l r j : ℤ) =
      ∑ i ∈ range r, ∑ k ∈ range r, pairWeight (l i) (l k) := by
    refine sum_congr rfl fun i _ => ?_
    simp_rw [hconj, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [pairWeight, ← sum_filter, filter_lt_range, sum_gap]
  simp only [hsum, sum_add_distrib, hA, hB, hCz, zero_add, add_zero]
  -- Compare each ordered row pair with its reverse.
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun k _ => pair_symm _ _
