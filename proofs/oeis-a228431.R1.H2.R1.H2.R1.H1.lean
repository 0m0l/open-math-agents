import OMAReductions.R_oeis_a228431_R1_H2_R1_H2_R1

-- Step oeis-a228431.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a228431.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 764 < n → n ≤ 915 → (n % 5 = 0 ∨ n % 5 = 2) → ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime

theorem OMA.solution : OMA.R_oeis_a228431_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a228431_R1_H2_R1_H2_R1.H1_holds

