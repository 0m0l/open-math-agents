import OMAStatements.S_oeis_a167481

open Finset OMA.S_oeis_a167481 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167481.main := by
  rintro (_ | _ | k) hn <;> try omega
  have s (j : ℕ) : a (j+1) = -2 * a j + (j+1).centralBinom := by
    simp only [a, sum_range_succ _ (j+1), mul_sum, Nat.sub_self, pow_zero, one_mul,
      Nat.centralBinom]
    congr 1
    exact sum_congr rfl fun x hx => by
      rw [Nat.succ_sub (mem_range_succ_iff.1 hx), pow_succ]
      ring
  have c := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ (k+1))
  push_cast at c
  simp [s]
  linear_combination c
