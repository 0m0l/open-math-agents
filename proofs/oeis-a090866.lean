import OMAStatements.S_oeis_a090866

-- Chebyshev: for primes q and p = 4q+1, 2 has order 4q mod p, checked prime by prime via
-- orderOf_eq_of_pow_and_pow_div_prime (Euler criterion for r = 2, and p does not divide 15 for r = q).
theorem OMA.solution : type_of% @OMA.S_oeis_a090866.main := fun h => h.mono <| by
  rintro p ⟨hp, h4, hq⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = 4 * q + 1 := ⟨(p-1)/4, by omega⟩
  simp at hq ⊢
  have := Fact.mk hp
  have h2 : (2 : ZMod (4*q+1)) ≠ 0 := Ring.two_ne_zero (by simp [ZMod.ringChar_zmod_n])
  refine ⟨hp, orderOf_eq_of_pow_and_pow_div_prime (by simp [hq.pos]) (by simpa using ZMod.pow_card_sub_one_eq_one h2) fun r hr hd => ?_⟩
  rcases hr.dvd_mul.1 hd with h | h
  · obtain rfl : r = 2 := by have := Nat.le_of_dvd (by norm_num) h; interval_cases r <;> norm_num at *
    rw [show 4*q/2 = (4*q+1)/2 by omega, Ne, ← ZMod.euler_criterion _ h2, ZMod.exists_sq_eq_two_iff (by omega)]
    rcases hq.eq_two_or_odd with rfl | h
    · norm_num at hp
    omega
  · rw [(Nat.prime_dvd_prime_iff_eq hr hq).1 h]
    norm_num [hq.ne_zero]
    intro h
    have h15 := (ZMod.natCast_eq_zero_iff 15 _).1 (by push_cast; linear_combination h)
    have : q < 4 := by have := Nat.le_of_dvd (by norm_num) h15; omega
    interval_cases q <;> norm_num at *
