import OMAReductions.R_oeis_a120121_R1

open OMA.S_oeis_a120121

theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rw [IsDigitTotientFixedPoint]
  have h : (Nat.digits 10 139968).prod * (Nat.digits 10 139968).sum = 2 ^ 6 * 3 ^ 8 := by decide
  rw [h, Nat.totient_mul (by decide),
    Nat.totient_prime_pow Nat.prime_two (by norm_num),
    Nat.totient_prime_pow Nat.prime_three (by norm_num)]
  norm_num
