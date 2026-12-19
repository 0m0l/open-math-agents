import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a023887.R1.H2.R1.H2.R1.H1.R1.H1: sigma_625(625) is not prime.
-- sigma_625(5^4) = 1 + x + x^2 + x^3 + x^4 with x = 5^625 = 5 * (5^312)^2, and
-- 1 + x + x^2 + x^3 + x^4 = (x^2 + 3x + 1)^2 - 5x(x + 1)^2 (Aurifeuillean factorization),
-- so it is the product of x^2 + 3x + 1 - 5^313 (x + 1) and x^2 + 3x + 1 + 5^313 (x + 1).

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1
  rw [sigma_apply_prime_pow Nat.prime_five]
  have h : ∑ j ∈ Finset.range (5 - 1 + 1), 5 ^ (j * 5 ^ (5 - 1)) =
      (5 ^ 1250 + 3 * 5 ^ 625 + 1 - 5 ^ 313 * (5 ^ 625 + 1)) *
        (5 ^ 1250 + 3 * 5 ^ 625 + 1 + 5 ^ 313 * (5 ^ 625 + 1)) := by
    decide +kernel
  rw [h]
  exact Nat.not_prime_mul (by decide +kernel) (by decide +kernel)
