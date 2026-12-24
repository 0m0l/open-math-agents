import OMAReductions.R_oeis_a218867_R1_H2_R1

-- Step oeis-a218867.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a218867.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 50150 < n → n ≤ 50300 → ∃ p q : ℕ, Counted n p q

theorem OMA.solution : OMA.R_oeis_a218867_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a218867_R1_H2_R1.H1_holds

