import OMAStatements.S_oeis_a400454

open OMA.S_oeis_a400454 ZMod in
theorem OMA.solution : type_of% @OMA.S_oeis_a400454.main := by
  intro k hk h
  have := Nat.one_lt_two_pow (by omega : k ≠ 0)
  obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 this.le
  have g : N k = 8 * (m^2 + m) + 1 := by simp [N, pow_add, e]; ring
  by_contra q
  have P := Nat.minFac_prime (by omega : N k ≠ 1)
  have d := (N k).minFac_dvd
  set p := (N k).minFac
  have := Fact.mk P
  have u := P.two_le.lt_of_ne fun h => by rw [← h] at d; omega
  have := Fact.mk u
  -- The minus sign pins down the exact order modulo the least prime divisor.
  have c : ((2 : ZMod p) ^ m) ^ 2 ^ (k + 1) = -1 := by
    simpa [pow_mul, show (N k - 1) / 4 = m * 2 ^ (k + 1) by rw [pow_succ 2, g, e]; ring_nf; omega] using (intCast_eq_intCast_iff _ _ _).2 (h.of_dvd (mod_cast d))
  have f : ((2 : ZMod p) ^ m) ^ 2 ^ (k + 1 + 1) = 1 := by rw [pow_succ 2, pow_mul, c]; simp
  have := orderOf_dvd_card_sub_one (ne_zero_pow (by simp) (f ▸ one_ne_zero))
  rw [orderOf_eq_prime_pow (c ▸ neg_one_ne_one) f, pow_succ, pow_succ, e] at this
  nlinarith [Nat.le_of_dvd (by omega) this, Nat.sub_add_cancel P.pos, Nat.minFac_sq_le_self (by omega) q]

