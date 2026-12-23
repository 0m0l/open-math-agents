import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides one of the
shifted prime powers in its unitary divisor sum. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hd : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv)
  right
  refine ⟨r, hr, hr2, ?_, hdiv⟩
  have hprime := Nat.prime_of_mem_primeFactors hr
  have hpos := hprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
  by_contra hsmall
  have he : n.factorization r = 1 := by omega
  rw [he, pow_one] at hdiv
  by_cases heq : r = P
  · subst r
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr hdiv)
  · have hrP := hmax r hr
    have hle := Nat.le_of_dvd (Nat.zero_lt_succ r : 0 < r + 1)
      (show P ∣ r + 1 by rwa [Nat.add_comm])
    have hrOdd := hprime.eq_two_or_odd.resolve_left hr2
    have hPOdd := hp.eq_two_or_odd
    have := hprime.two_le
    omega
