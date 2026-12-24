import OMAReductions.R_oeis_a391120_R1_H1_R1_H2_R1

-- Step oeis-a391120.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a391120.R1.H1.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n ≤ 1300 → 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) → n % 1000 ∈ ([502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ) →     ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

theorem OMA.solution : OMA.R_oeis_a391120_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a391120_R1_H1_R1_H2_R1.H1_holds

