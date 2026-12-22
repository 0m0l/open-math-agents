import OMAReductions.R_oeis_a248004_R1

-- Agent: codex
-- Model: gpt-6


private theorem nth_prime_nineteen : Nat.nth Nat.Prime 7 = 19 := by
  rw [← (show Nat.count Nat.Prime 19 = 7 by decide), Nat.nth_count (by decide)]

theorem OMA.solution : OMA.R_oeis_a248004_R1.H3 := by
  unfold OMA.R_oeis_a248004_R1.H3 OMA.S_oeis_a248004.prime
  refine ⟨⟨3, by decide, ?_⟩, ⟨4, by decide, ?_⟩,
    ⟨5, by decide, ?_⟩, ⟨2, by decide, ?_⟩⟩
  · change Nat.nth Nat.Prime 2 ≡ 1 [MOD 4]
    rw [Nat.nth_prime_two_eq_five]
    decide
  · change Nat.nth Nat.Prime 7 ≡ 1 [MOD 6]
    rw [nth_prime_nineteen]
    decide
  · change 6 ∣ Nat.nth Nat.Prime 4 + 1
    rw [Nat.nth_prime_four_eq_eleven]
    decide
  · change 4 ∣ Nat.nth Nat.Prime 3 + 1
    rw [Nat.nth_prime_three_eq_seven]
    decide
