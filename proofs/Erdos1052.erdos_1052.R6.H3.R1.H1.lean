import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

-- Step Erdos1052.erdos_1052.R6.H3.R1.H1. Shorter proof (the first solve keeps its credit).
-- An odd prime power that is 1 mod 3 is 1 mod 6 and at least 7; for p = 2 mod 3 the exponent is even,
-- so 1 + p ^ e = 1 + (odd)^2 is twice an odd number.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H1 := by
  intro n _ _ _ h3 p hp
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hpm
  have hx := h3 p hpm hp2
  have ho := hpp.odd_of_ne_two hp2
  obtain ⟨j, hj⟩ := ho.pow (n := n.factorization p)
  have he := hpp.factorization_pos_of_dvd hn0 hpd
  have := Nat.le_self_pow he.ne' p
  have := hpp.two_le
  refine ⟨by omega, by omega, fun hmod => ?_⟩
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' (n.factorization p)
  · obtain ⟨k, hk⟩ := ho.pow (n := r)
    have hx : 1 + p ^ n.factorization p = 2 * (2 * (k * k + k) + 1) := by rw [hr, pow_mul', hk]; ring
    refine ⟨⟨r, by omega⟩, by omega, ?_⟩
    rw [hx, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
  · rw [hr, Nat.pow_mod, hmod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hx
    norm_num at hx
