import OMAStatements.S_oeis_a051487

-- The two factorizations come from Salem Levinstein's counterexample for A108569.
/-! Counterexample at the odd `k = 8488966395 = 3 · 5 · 7 · 13 · 19 · 327317`: `φ k = 3393612288`, and
`k - φ k = 5095354107 = 3 · 1033 · 1644193` has the same totient.
Original proof: George Pickett (git author); this is a shorter version of it. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051487.main) := fun h =>
  absurd (h 8488966395 (by decide) (by
    rw [show 8488966395 = 3 * 5 * 7 * 13 * 19 * 327317 from rfl]
    simp (disch := norm_num) only [Nat.totient_mul, Nat.totient_prime]
    norm_num
    rw [show 5095354107 = 3 * 1033 * 1644193 from rfl]
    simp (disch := norm_num) only [Nat.totient_mul, Nat.totient_prime])) (by decide)
