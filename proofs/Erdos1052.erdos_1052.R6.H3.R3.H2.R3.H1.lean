import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3.H1 := by
  rintro _ h ⟨k, rfl⟩
  by_contra! H
  have key : ∀ q ∈ (1 + 2 ^ (4 * k)).primeFactors,
      q ^ (1 + 2 ^ (4 * k)).factorization q % 3 = 1 := by
    intro q hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hp := Nat.prime_of_mem_primeFactors hq
    obtain ⟨m, hm⟩ := Nat.pow_pow_add_primeFactors_one_lt (a := 2 ^ k) (n := 2) hp
      ((even_two.pow_of_ne_zero (by omega)).one_add.ne_two_of_dvd_nat hd)
      (by rwa [← pow_mul, add_comm, mul_comm])
    have := hp.eq_one_or_self_of_dvd 3
    have := H q hq
    rcases Nat.even_or_odd ((1 + 2 ^ (4 * k)).factorization q) with ⟨j, hj⟩ | ho
    · rw [hj, ← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod q]
      rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h <;> simp [h]
    · have : ¬q % 24 = 17 := fun h => this h ho
      rw [Nat.pow_mod, (by omega : q % 3 = 1)]
      simp
  have h3 : (1 + 2 ^ (4 * k)) % 3 = 1 := by
    rw [Nat.prod_primeFactors_pow_factorization (by positivity : 1 + 2 ^ (4 * k) ≠ 0),
      Finset.prod_nat_mod, Finset.prod_eq_one key]
    decide
  have h4 : 2 ^ (4 * k) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  omega
