import OMAReductions.R_oeis_a351064_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a351064.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a351064.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 80335 < n → n ≤ 80485 → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

theorem OMA.solution : OMA.R_oeis_a351064_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a351064_R1_H2_R1_H2_R1_H2_R1.H1_holds
