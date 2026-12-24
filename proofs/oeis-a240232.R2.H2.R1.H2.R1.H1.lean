import OMAReductions.R_oeis_a240232_R2_H2_R1_H2_R1

-- Step oeis-a240232.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a240232.R2.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ p : ℕ, 2150 < p → p ≤ 2300 → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem OMA.solution : OMA.R_oeis_a240232_R2_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a240232_R2_H2_R1_H2_R1.H1_holds

