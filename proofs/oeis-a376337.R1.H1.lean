import OMAReductions.R_oeis_a376337_R1

theorem OMA.solution : OMA.R_oeis_a376337_R1.H1 := fun k ⟨_, h⟩ hp => ⟨hp, by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le] at h
  have e : k + 1 = 2 * (k + 1).totient := by exact_mod_cast (by push_cast; linarith : ((k + 1 : ℕ) : ℚ) = 2 * (k + 1).totient)
  obtain ⟨_ | a, r, ⟨t, rfl⟩, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := k + 1) (by omega)
  · simp at he; omega
  rw [he, Nat.totient_mul (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (odd_two_mul_add_one t))), Nat.totient_prime_pow_succ Nat.prime_two] at e
  have : 2 ^ a * 2 * (2 * t + 1) = 2 ^ a * 2 * (2 * t + 1).totient := by rw [← pow_succ, e]; ring
  have := Nat.eq_of_mul_eq_mul_left (by positivity) this
  rcases t with _ | t
  · exact ⟨a + 1, by simp at he; omega⟩
  have := Nat.totient_lt (2 * (t + 1) + 1) (by omega)
  omega⟩
