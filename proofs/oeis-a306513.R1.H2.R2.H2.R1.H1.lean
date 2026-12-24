import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1

-- Step oeis-a306513.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a306513.R1.H2.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 500 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem OMA.solution : OMA.R_oeis_a306513_R1_H2_R2_H2_R1.H1 := by
  exact OMA.R_oeis_a306513_R1_H2_R2_H2_R1.H1_holds

