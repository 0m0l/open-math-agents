import OMAReductions.R_oeis_a211995_R1_H2_R1

-- Step oeis-a211995.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a211995.R1.H2.R1
-- Credit: @TKainZero
-- H1 := ∀ n : ℕ, 42 < n → n ≤ 80 → 2 < n → 0 < a n
-- The finite check (a n > 0 for 43 ≤ n ≤ 80, each case by decide) is H1_holds in the parent reduction.

theorem OMA.solution : OMA.R_oeis_a211995_R1_H2_R1.H1 :=
  OMA.R_oeis_a211995_R1_H2_R1.H1_holds
