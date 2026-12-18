import OMAStatements.S_oeis_a309353

/-- An odd prime divisor cannot be a totient, since the only odd totient is one. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a309353.main := by
  intro m k hm h
  rcases k.eq_two_pow_or_exists_odd_prime_and_dvd with hk | ⟨q, hq, hd, ho⟩
  · exact hk
  have : q ∈ k.divisors := by cases k <;> simp_all
  rw [← h, Finset.mem_image] at this
  obtain ⟨d, -, rfl⟩ := this
  exfalso
  exact Nat.not_prime_one (Nat.odd_totient_iff_eq_one.mp ho ▸ hq)
