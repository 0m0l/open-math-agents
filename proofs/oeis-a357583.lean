import OMAStatements.S_oeis_a357583
import Mathlib

open Finset hiding convolution
open OMA.S_oeis_a357583 Polynomial
theorem OMA.solution : type_of% @OMA.S_oeis_a357583.main := by
  refine ⟨?h ℕ _, ?h⟩
  intro S _ w m
  have F : ∀ m n p, recursion w m p = ∑ k ∈ range (m + n + 1), ∑ i ∈ range (m + 1), C (convolution w k i * w (m + (p + 1) - i)) * X ^ k :=
    (·.rec (by simp [recursion, sum_range_succ', convolution]) fun m ih n p => by
      rw [recursion, ih (n + 1), ih n]
      simp only [Nat.succ_add, sum_range_succ _ (m + 1), sum_add_distrib]
      congr 1
      simp [sum_range_succ' _ (_ + 1), mul_sum, convolution, pow_succ', mul_assoc, mul_comm, mul_left_comm])
  rw [rowPolynomial, F m 0, sum_range_succ']
  simp [convolution, mul_sum, sum_mul, pow_succ', mul_left_comm]
