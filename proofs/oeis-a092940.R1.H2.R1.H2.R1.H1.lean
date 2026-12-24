import OMAReductions.R_oeis_a092940_R1_H2_R1_H2_R1

-- Step oeis-a092940.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a092940.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 541 < 6 * m + 5 → m ≤ 240 → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

theorem OMA.solution : OMA.R_oeis_a092940_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a092940_R1_H2_R1_H2_R1.H1_holds
