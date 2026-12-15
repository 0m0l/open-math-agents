import OMAReductions.R_oeis_a244349_R1

-- Step oeis-a244349.R1.H2: hypothesis H2 of reduction oeis-a244349.R1
-- Credit: @Pampasgras
-- H2 := ∀ j a : ℕ, 0 < j → j ≤ 2 ^ a → IsPractical (j * 2 ^ a)
-- Proof: this is the theorem practical_mul_two_pow of the reduction module itself
-- (binary expansions of the quotient and the remainder of t by j give disjoint divisor sums).

theorem OMA.solution : OMA.R_oeis_a244349_R1.H2 := by
  intro j a hj hja
  exact OMA.R_oeis_a244349_R1.practical_mul_two_pow j a hj hja
