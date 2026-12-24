import OMAStatements.S_mo_488704

/-! Counterexample to the last clause at `a = 6`, `b = 8241414`, `x = 72990721`. Here `x` is prime, so
`φ x = 72990720`, and `6 x + b = 446185740 = 2² · 3 · 5 · 7 · 11 · 13 · 17 · 19 · 23` has the same totient
`2 · 2 · 4 · 6 · 10 · 12 · 16 · 18 · 22 = 72990720`.
Original proof: caa1982 (git author); this is a shorter version of it. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488704.main) := fun h =>
  h.2.2.2.2.2 6 8241414 le_rfl ⟨72990721, by decide, by
    rw [show 6 * 72990721 + 8241414 = 2 ^ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 from rfl]
    simp (disch := norm_num) only [Nat.totient_mul, Nat.totient_prime, Nat.totient_prime_pow]; rfl⟩
