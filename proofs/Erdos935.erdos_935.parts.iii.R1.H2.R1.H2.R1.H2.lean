import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1

-- P. Erdős (1976), Problems and results on number theoretic properties of consecutive integers
-- and related questions, pp. 25–44. https://www.erdosproblems.com/935
-- Erdős 935(iii), reduction by tox5tox5. Mathlib's Nat factorization API
-- (Stuart Presnell and contributors) lets us compare the exponents prime by prime.
theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  unfold Erdos367.B
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split_ifs
  · rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right h (by omega)


