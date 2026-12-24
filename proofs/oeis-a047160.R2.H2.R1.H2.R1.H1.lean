import OMAReductions.R_oeis_a047160_R2_H2_R1_H2_R1

-- Step oeis-a047160.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a047160.R2.H2.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 10151 < n → n ≤ 10301 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem OMA.solution : OMA.R_oeis_a047160_R2_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a047160_R2_H2_R1_H2_R1.H1_holds
