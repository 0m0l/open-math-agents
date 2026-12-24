import OMAReductions.R_oeis_a281659_R1_H1_R1_H1_R1

-- Step oeis-a281659.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a281659.R1.H1.R1.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ core : ℕ, 340 < core → core ≤ 640 → Even core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P core x y z w

theorem OMA.solution : OMA.R_oeis_a281659_R1_H1_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a281659_R1_H1_R1_H1_R1.H1_holds
