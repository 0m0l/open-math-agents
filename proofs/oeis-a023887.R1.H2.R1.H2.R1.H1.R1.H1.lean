import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a023887.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction
-- oeis-a023887.R1.H2.R1.H2.R1.H1.R1
-- Credit: @eraZnus
-- σ_625(625) = Φ₅(x) with x = 5^625 = 5y², y = 5^312, and the Aurifeuillean factorization
-- Φ₅(5y²) = (25y⁴ + 25y³ + 15y² + 5y + 1)(25y⁴ - 25y³ + 15y² - 5y + 1) gives a proper divisor;
-- divisibility and the size bounds are checked by kernel evaluation.

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1 := by
  apply Nat.not_prime_of_dvd_of_lt
    (m := 25 * (5 ^ 312) ^ 4 + 25 * (5 ^ 312) ^ 3 + 15 * (5 ^ 312) ^ 2 + 5 * 5 ^ 312 + 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel
