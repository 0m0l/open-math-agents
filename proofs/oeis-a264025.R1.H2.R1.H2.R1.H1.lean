import OMAReductions.R_oeis_a264025_R1_H2_R1_H2_R1

-- Step oeis-a264025.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a264025.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 2000 < n → n ≤ 2150 → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

theorem OMA.solution : OMA.R_oeis_a264025_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a264025_R1_H2_R1_H2_R1.H1_holds

