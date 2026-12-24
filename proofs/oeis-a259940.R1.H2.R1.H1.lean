import OMAReductions.R_oeis_a259940_R1_H2_R1

-- Step oeis-a259940.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a259940.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ a : ℕ, 300 < a → a ≤ 450 → InA a → 1 < a →     ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem OMA.solution : OMA.R_oeis_a259940_R1_H2_R1.H1 :=
  OMA.R_oeis_a259940_R1_H2_R1.H1_holds
