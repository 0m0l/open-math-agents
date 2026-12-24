import OMAReductions.R_oeis_a092940_R1_H2_R1_H1_R1

-- Step oeis-a092940.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a092940.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 541 < 6 * m + 1 → m ≤ 240 → Nat.Prime (6 * m + 1) → ¬ Nat.Prime (2 * (6 * m + 1) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 1) ∧ Nat.Prime (6 * (m + d) + 1)

theorem OMA.solution : OMA.R_oeis_a092940_R1_H2_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a092940_R1_H2_R1_H1_R1.H1_holds

