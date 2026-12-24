import OMAStatements.S_mo_496220
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic

namespace OMA.S_mo_496220

open Finset Polynomial

private noncomputable def total (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range (n+1), R n j

private noncomputable def tailWeight (n k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Ico k n, R n j

private lemma diagonal (n : ℕ) : R n n = 1 := by
  cases n <;> simp [R]

private lemma total_eq (n : ℕ) : total n = 1 + tailWeight n 0 := by
  rw [total, sum_range_succ, diagonal, tailWeight, Nat.Ico_zero_eq_range, add_comm]

private lemma total_zero : total 0 = 1 := by
  simp [total, R]

private lemma R_off_diag (n k : ℕ) (hk : k ≤ n) :
    R (n+1) k = (X : Polynomial ℤ)^k * (total n + tailWeight n k) := by
  rw [R]
  split_ifs <;> try omega
  rw [← total]
  have h : total n = (∑ j ∈ range k, R n j) + tailWeight n k + 1 := by
    rw [total, sum_range_succ, diagonal, tailWeight, sum_range_add_sum_Ico _ hk]
  linear_combination (X : Polynomial ℤ)^k * h

private lemma tail_step (n k : ℕ) :
    tailWeight (n+1) k = ∑ j ∈ Icc k n, (X : Polynomial ℤ)^j * (total n + tailWeight n j) := by
  rw [tailWeight, Ico_add_one_right_eq_Icc]
  apply sum_congr rfl
  exact fun j hj => R_off_diag n j (mem_Icc.mp hj).2

private lemma block_at_zero (m : ℕ) : block m 0 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [block, ih]

private lemma block_shrink (m k hi n : ℕ) (h : hi ≤ n) :
    (∑ j ∈ Icc k n, (X : Polynomial ℤ)^j * block (m+1) j hi) = block (m+2) k hi := by
  rw [block]
  symm
  apply sum_subset (Icc_subset_Icc_right h)
  intro j hj hj'
  have hlt : hi < j := by
    have h1 := (mem_Icc.mp hj).1
    have h2 := mt mem_Icc.mpr hj'
    omega
  rw [block, Icc_eq_empty_of_lt hlt, sum_empty, mul_zero]

private lemma tail_formula (n k : ℕ) :
    tailWeight n k =
      ∑ i ∈ range n, block (i+1) k (n-(i+1)) * total (n-(i+1)) := by
  induction n generalizing k with
  | zero => simp [tailWeight]
  | succ n ih =>
    rw [tail_step, sum_range_succ']
    simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.add_sub_add_right]
    simp_rw [ih, mul_add, sum_add_distrib]
    rw [← sum_mul, show (∑ j ∈ Icc k n, (X : Polynomial ℤ)^j) = block 1 k n by simp [block],
      add_comm]
    congr 1
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, block_shrink i k _ n (Nat.sub_le _ _)]

private lemma total_ordered : ∀ n : ℕ, 0 < n → total n = 2 * ordered n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [total_eq, tail_formula, ordered.eq_2]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, block_at_zero, total_zero, ordered.eq_1,
      one_mul]
    have he :
        (∑ i ∈ range n, block (i+1) 0 (n-i) * total (n-i)) =
          2 * ∑ i ∈ range n, block (i+1) 0 (n-i) * ordered (n-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [ih (n-i) (by omega) (by have h := mem_range.mp hi; omega)]
      ring
    rw [he]
    ring

end OMA.S_mo_496220

open OMA.S_mo_496220 in
theorem OMA.solution : type_of% @OMA.S_mo_496220.main := by
  intro n hn
  have hr : R (n+1) 0 + 1 = 2 * total n := by
    simp [R, total]
  rw [hr, total_ordered n hn]
  ring
