import OMAStatements.S_oeis_a195673
import Mathlib

open OMA.S_oeis_a195673 Polynomial

theorem z (p q : ℤ) : ∀ n k, n < k → T p q n k = 0
  | 0, k, h => by simp [T, show k ≠ 0 by omega]
  | 1, k, h => by simp [T, show k ≠ 0 by omega]
  | n + 2, k, h => by
    simp [T, z p q (n + 1) k (by omega), z p q n (k - 2) (by omega), show 2 ≤ k by omega]

theorem r (p q : ℤ) (n : ℕ) : poly p q (n + 2) = X * poly p q (n + 1) - poly p q n := by
  have e1 : ∑ k ∈ Finset.range (n + 3), C (T p q (n + 1) k) * X ^ (n + 2 - k)
      = X * poly p q (n + 1) := by
    rw [Finset.sum_range_succ, z p q (n + 1) (n + 2) (by omega)]
    simp only [map_zero, zero_mul, add_zero, poly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      have := Finset.mem_range.mp hk
      rw [show n + 2 - k = n + 1 - k + 1 by omega, pow_succ]; ring
  have e2 : ∑ k ∈ Finset.range (n + 3),
      C (if 2 ≤ k then T p q n (k - 2) else 0) * X ^ (n + 2 - k) = poly p q n := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [poly]
  rw [← e1, ← e2, ← Finset.sum_sub_distrib, poly]
  exact Finset.sum_congr rfl fun k _ => by rw [T, C_sub, sub_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a195673.main := by
  intro p q n
  induction n using Nat.twoStepInduction with
  | zero => simp [poly, T]
  | one => simp [poly, T]; ring
  | more n a b => rw [r, r]; push_cast; push_cast at b; rw [Chebyshev.S_add_two, ← a, ← b]; ring
