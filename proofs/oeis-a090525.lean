import OMAStatements.S_oeis_a090525

theorem OMA.solution : type_of% @OMA.S_oeis_a090525.main := fun n hn h => by
  have : 4 ≤ n ^ n := (Nat.pow_le_pow_left hn 2).trans (Nat.pow_le_pow_right (by omega) hn)
  rcases Nat.sInf_eq_zero.1 h with h | h
  · exact Nat.not_prime_zero (by simpa using h)
  · exact h.subset (show (n ^ n / (n ^ n / 2)).Prime by
      rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]; exact Nat.prime_two)
