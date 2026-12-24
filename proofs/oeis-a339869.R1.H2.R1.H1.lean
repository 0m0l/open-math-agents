import OMAReductions.R_oeis_a339869_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a339869_R1_H2_R1.H1 := by
  intro n k _ _ _ h
  subst h
  have h6 : Nat.totient 6 = 2 := by
    first
    | decide +kernel
    | decide
    | (rw [show (6:ℕ) = 2 * 3 from rfl, Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_two, Nat.totient_prime (by norm_num)])
  rw [h6]
  omega
