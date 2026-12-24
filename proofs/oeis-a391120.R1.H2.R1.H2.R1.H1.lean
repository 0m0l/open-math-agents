import OMAReductions.R_oeis_a391120_R1_H2_R1_H2_R1

-- Step oeis-a391120.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a391120.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n ≤ 1300 → 2 < n → n % 10 = 1 → n % 1000 ∈ ([501, 521, 561, 601, 651, 681, 741, 751, 801, 851, 861] : List ℕ) →     ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

theorem OMA.solution : OMA.R_oeis_a391120_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a391120_R1_H2_R1_H2_R1.H1_holds

