import OMAReductions.R_oeis_a343326_R1_H2_R2_H1_R1

-- Step oeis-a343326.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a343326.R1.H2.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 400 < n → n ≤ 800 → n.Prime → ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12)

theorem OMA.solution : OMA.R_oeis_a343326_R1_H2_R2_H1_R1.H1 := by
  exact OMA.R_oeis_a343326_R1_H2_R2_H1_R1.H1_holds

