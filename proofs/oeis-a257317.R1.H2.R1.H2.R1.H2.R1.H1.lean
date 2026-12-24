import OMAReductions.R_oeis_a257317_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a257317.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a257317.R1.H2.R1.H2.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

theorem OMA.solution : OMA.R_oeis_a257317_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a257317_R1_H2_R1_H2_R1_H2_R1.H1_holds
