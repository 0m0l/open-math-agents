import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2
-- Credit: @dreadloop
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 11 → IsPrimePow n ∨ n = 6 ∨ n = 10

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  have h4 : IsPrimePow (4 : ℕ) := by
    simpa using (Nat.prime_two.isPrimePow).pow (k := 2) (by norm_num)
  have h8 : IsPrimePow (8 : ℕ) := by
    simpa using (Nat.prime_two.isPrimePow).pow (k := 3) (by norm_num)
  have h9 : IsPrimePow (9 : ℕ) := by
    simpa using (Nat.prime_three.isPrimePow).pow (k := 2) (by norm_num)
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl h4
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl Nat.prime_seven.isPrimePow
  · exact Or.inl h8
  · exact Or.inl h9
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl Nat.prime_eleven.isPrimePow
