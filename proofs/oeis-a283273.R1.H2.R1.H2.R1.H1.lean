import OMAReductions.R_oeis_a283273_R1_H2_R1_H2_R1

-- Step oeis-a283273.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a283273.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 500 → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem OMA.solution : OMA.R_oeis_a283273_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a283273_R1_H2_R1_H2_R1.H1_holds
