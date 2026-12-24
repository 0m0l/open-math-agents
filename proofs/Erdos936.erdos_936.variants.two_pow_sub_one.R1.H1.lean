import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1.H1 := by
  intro c h k
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h.ne']
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p q =>
    pow_dvd_pow p (((Nat.prime_of_mem_primeFactors q).pow_dvd_iff_le_factorization h.ne').1 (k p q))
