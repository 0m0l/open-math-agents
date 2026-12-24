import OMAReductions.R_oeis_a282972_R1_H2_R1

-- Step oeis-a282972.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a282972.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 150 → ¬16 ∣ n →     ∃ d ∈ [1, 2, 10, 13, 26, 29, 34, 146, 362, 397, 442, 482, 1453, 1810, 11002], ∃ x t w : ℕ, 0 < w ∧ 4*x^4+d*t^2+w^2=n

theorem OMA.solution : OMA.R_oeis_a282972_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a282972_R1_H2_R1.H1_holds

