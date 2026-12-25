import OMAReductions.R_oeis_a115060_R1

-- Step oeis-a115060.R1.H2: hypothesis H2 of reduction oeis-a115060.R1
-- Credit: @Stewasev
-- H2 := ∀ n : ℕ, 0 ≤ aliquotSum n

theorem OMA.solution : OMA.R_oeis_a115060_R1.H2 := by
  intro n
  exact Nat.zero_le _
