import OMAReductions.R_oeis_a135730_R3_H2_R1

-- Step oeis-a135730.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a135730.R3.H2.R1
-- H1 := ∀ n : ℕ, n ≤ 1589 → n % 16 = 5 → ∃ k : ℕ, threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

theorem OMA.solution : OMA.R_oeis_a135730_R3_H2_R1.H1 :=
  OMA.R_oeis_a135730_R3_H2_R1.H1_holds
