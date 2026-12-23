import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1

-- Credit: @longvvy
/-! Previous proof credited @longvvy (#246186); shortened by @cgaray using Claude Code.
Evaluate the shifted prime-power product over the prime factors 2, 19, 181 in one simp. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1.H2 := by
  intro a h ha hh
  have p : Nat.Prime 181 := by norm_num
  have q : Nat.factorization 361 = Finsupp.single 19 2 :=
    (by norm_num : Nat.Prime 19).factorization_pow (k := 2)
  simp [Nat.primeFactors_mul, Nat.factorization_mul, Nat.primeFactors_prime_pow, ha.ne', hh.ne',
    Nat.prime_two, p, Nat.prime_two.factorization_pow, p.factorization_pow, q, Finset.prod_insert]
  ring
