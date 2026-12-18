import OMAStatements.S_oeis_a039692

/- R. J. Mathar's row-sum conjecture for A039692, using Vladimir Kruchinin's entry
formula. First Lean proof in PR #25469. Its exchange of sums and Fibonacci diagonal
are retained here. Summing the Stirling recurrence directly gives the factorial. -/

open Finset OMA.S_oeis_a039692

private lemma r (n k : ℕ) (h : k ≤ n) :
    ∑ m ∈ range (n + 1), Nat.stirlingFirst k m = k.factorial := by
  induction k with
  | zero => simp [sum_range_succ', Nat.stirlingFirst]
  | succ k i =>
    have p := i (by omega)
    have s : ∑ m ∈ range n, k * Nat.stirlingFirst k (m+1) = k * k.factorial := by
      rw [← p, mul_sum, sum_range_succ']
      cases k <;> simp
    rw [sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (by omega), add_zero] at p
    rw [sum_range_succ']
    simp only [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero,
      add_zero, sum_add_distrib, s, p, Nat.factorial_succ, Nat.add_mul, one_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a039692.main := by
  intro n _
  unfold entry
  rw [← mul_sum, sum_comm, Nat.fib_succ_eq_sum_choose,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun k h => ?_
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum, r n k (by simpa using h)]
  field_simp

