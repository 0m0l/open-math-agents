import OMAReductions.R_oeis_a391120_R1_H1_R1_H1_R1

-- Step oeis-a391120.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a391120.R1.H1.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n ≤ 1300 → 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) → n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ) →     ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

theorem OMA.solution : OMA.R_oeis_a391120_R1_H1_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a391120_R1_H1_R1_H1_R1.H1_holds

