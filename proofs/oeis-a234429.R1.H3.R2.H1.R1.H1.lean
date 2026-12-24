import OMAReductions.R_oeis_a234429_R1_H3_R2_H1_R1

-- Step oeis-a234429.R1.H3.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a234429.R1.H3.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 7 ≤ m → m ≤ 88 → m % 9 = 7 →   ∃ p : ℕ, p.Prime ∧ p ^ 2 % 9 = 7 ∧ m ≤ digitSum (p ^ 2) ∧ digitSum (p ^ 2) < m + 18

theorem OMA.solution : OMA.R_oeis_a234429_R1_H3_R2_H1_R1.H1 := by
  exact OMA.R_oeis_a234429_R1_H3_R2_H1_R1.H1_holds

