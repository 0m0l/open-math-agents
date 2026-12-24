import OMAReductions.R_oeis_a393131_R1_H2_R1

-- Step oeis-a393131.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a393131.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ B : ℕ, B ≤ 863 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧     ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem OMA.solution : OMA.R_oeis_a393131_R1_H2_R1.H1 :=
  OMA.R_oeis_a393131_R1_H2_R1.H1_holds
