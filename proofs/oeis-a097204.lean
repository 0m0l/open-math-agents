import OMAStatements.S_oeis_a097204

open OMA.S_oeis_a097204 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a097204.main := by
  let v (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ)
  have A n : a n = v n - 2 ^ n := by
    simp only [a, v, mul_sub, mul_one, sum_sub_distrib, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, mul_comm, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have V n : v (n + 1) = (n + 1) * v n + 1 := by
    simp only [v, sum_range_succ', Nat.descFactorial_zero, Nat.succ_descFactorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_sum]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [A, V]
  ring
