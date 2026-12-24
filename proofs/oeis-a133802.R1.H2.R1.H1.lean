import OMAReductions.R_oeis_a133802_R1_H2_R1

-- Step oeis-a133802.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a133802.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 10000 < n → n ≤ 10400 → Even n → ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q

theorem OMA.solution : OMA.R_oeis_a133802_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a133802_R1_H2_R1.H1_holds
