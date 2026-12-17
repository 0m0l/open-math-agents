import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H3_R41

/-! If the least odd prime factor of a unitary perfect number occurs with exponent one,
it is a Mersenne prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H3_R41.H2 := by
  intro n p hn hp hp_ne_two hmin hexp
  have hfactor : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    simpa only [hexp, pow_one, Nat.add_comm p 1] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨k, hk⟩ := hodd
    have hr_ne_two : r ≠ 2 := by omega
    have hr_not_dvd_two : ¬ r ∣ 2 := fun h =>
      hr_ne_two ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn := (hr.dvd_mul.mp (hd.trans hfactor)).resolve_left hr_not_dvd_two
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr_ne_two
    have hp_odd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hp_ne_two
    have heq : p + 1 = 2 * ((p + 1) / 2) := by omega
    have hhalf := (hr.dvd_mul.mp (heq ▸ hd : r ∣ 2 * ((p + 1) / 2))).resolve_left hr_not_dvd_two
    have hp_two := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) hhalf
    omega
