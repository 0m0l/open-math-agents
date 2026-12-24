import OMAReductions.R_oeis_a344620_R2_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e62501313c06cc1f7e486d7a0e4bf3f1e89e2817/reductions/oeis-a344620.R2.H1.R1.lean
-- Credit: @josephabickel (explicit witnesses and H1_holds)
-- Explicit witnesses for primes p with 829 ≤ p ≤ 1429 of H1 of oeis-a344620.R2; composite p are contradictory.

theorem OMA.solution : OMA.R_oeis_a344620_R2_H1_R1.H1 :=
  OMA.R_oeis_a344620_R2_H1_R1.H1_holds
