import OMAReductions.R_oeis_a059917_R1

-- Step oeis-a059917.R1.H1: hypothesis H1 of reduction oeis-a059917.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 6 < n → n ≤ 11 → ¬ (a n).Prime
-- Each a(n) = (3^(2^n) + 1)/2 with 6 < n ≤ 11 has the small prime factor p listed in the reduction:
-- n=7: 257, 8: 12289, 9: 134382593, 10: 59393, 11: 790529.
-- a(11) has under 1000 decimal digits, so the kernel checks `a n % p = 0` and `p < a n` directly
-- with its built-in (GMP-backed) natural number arithmetic.

open OMA.S_oeis_a059917

/-- If `p ∣ a n` and `2 ≤ p < a n`, then `a n` is not prime. -/
private lemma not_prime_of (n p : ℕ) (h1 : a n % p = 0) (h2 : 2 ≤ p) (h3 : p < a n) :
    ¬ (a n).Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) h2 h3

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n h6 h11
  interval_cases n
  · exact not_prime_of 7 257 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact not_prime_of 8 12289 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact not_prime_of 9 134382593 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact not_prime_of 10 59393 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact not_prime_of 11 790529 (by decide +kernel) (by norm_num) (by decide +kernel)
