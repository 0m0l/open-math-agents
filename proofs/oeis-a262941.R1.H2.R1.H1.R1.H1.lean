import OMAReductions.R_oeis_a262941_R1_H2_R1_H1_R1

-- Step oeis-a262941.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a262941.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 200 < n → n ≤ 500 → Even n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

theorem OMA.solution : OMA.R_oeis_a262941_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a262941_R1_H2_R1_H1_R1.H1_holds

