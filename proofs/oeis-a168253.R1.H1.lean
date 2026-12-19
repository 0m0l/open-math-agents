import OMAReductions.R_oeis_a168253_R1

/-!
`5` is prime, its neighbouring primes are `3` and `7`, and `(5 - 3) / (7 - 5) = 1` has
denominator `1`.
-/

theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  unfold OMA.R_oeis_a168253_R1.H1 OMA.S_oeis_a168253.good
  have hc : Nat.count Nat.Prime 5 = 2 := by decide +kernel
  rw [hc, show 2 - 1 = 1 from rfl, Nat.nth_prime_one_eq_three, show 2 + 1 = 3 from rfl,
    Nat.nth_prime_three_eq_seven]
  norm_num
