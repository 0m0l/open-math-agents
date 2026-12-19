import OMAReductions.R_oeis_a348319_R1

-- Step oeis-a348319.R1.H1: hypothesis H1 of reduction oeis-a348319.R1
-- Credit: @ToshikiShimizu
-- H1 := ∀ n k : ℕ, 1 < n → 5 ≤ k → n ≤ 10 → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

theorem OMA.solution : OMA.R_oeis_a348319_R1.H1 := by
  intro n k hn1 hk5 hn10 hk6
  unfold OMA.S_oeis_a348319.IsDecimalPalindrome
  interval_cases n <;> interval_cases k <;> decide
