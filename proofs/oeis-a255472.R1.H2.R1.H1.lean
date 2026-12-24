import OMAReductions.R_oeis_a255472_R1_H2_R1

-- Step oeis-a255472.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a255472.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 →     3 < n →     ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem OMA.solution : OMA.R_oeis_a255472_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a255472_R1_H2_R1.H1_holds

