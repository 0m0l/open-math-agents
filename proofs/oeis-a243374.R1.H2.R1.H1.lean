import OMAReductions.R_oeis_a243374_R1_H2_R1

-- Step oeis-a243374.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a243374.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 200 < n → n ≤ 500 → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem OMA.solution : OMA.R_oeis_a243374_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a243374_R1_H2_R1.H1_holds

