import OMAStatements.S_oeis_a345938

open OMA.S_oeis_a345938 Nat Rat in
theorem OMA.solution : type_of% @OMA.S_oeis_a345938.main := by
  have U n (h : Squarefree n) : uphi n = φ n := by
    rw [totient_eq_prod_factorization h.ne_zero]
    exact Finset.prod_congr rfl fun p _ => by simp_all [factorization_eq_one_of_squarefree h]
  use fun | n+1, _, _ => by by_cases n = 0 <;> simp_all [a, A160595, natCast_div_eq_divInt, num_mkRat]
  intro n h _ d
  have := @squarefree_iff_prime_squarefree n |>.2 fun p q ⟨k, e⟩ => by
    rw [e, mul_assoc, totient_mul_of_prime_of_dvd q ⟨k, rfl⟩] at d
    exact q.not_dvd_one ((dvd_sub_iff_right (by grind) ⟨_, rfl⟩).1 (.trans ⟨_, rfl⟩ d))
  simp_all [a, gcd_eq_right, ← squarefree_and_prime_pow_iff_prime, pos_of_gt h]
