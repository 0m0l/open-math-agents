import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3

-- Shorter proof: ported from the twin step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H3.R3.H3 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3.H3 := by
  rintro n hn p k hp rfl
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  by_cases hk : k = 0
  · subst k
    simp at h
  · rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton] at h
    simp only [hp.factorization_pow, Finsupp.single_eq_same] at h
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
    omega
