import OMAReductions.R_oeis_a393460_R1_H1_R1_H4_R1

-- Step oeis-a393460.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a393460.R1.H1.R1.H4.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 9000 < n → n ≤ 9300 → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

theorem OMA.solution : OMA.R_oeis_a393460_R1_H1_R1_H4_R1.H1 :=
  OMA.R_oeis_a393460_R1_H1_R1_H4_R1.H1_holds

