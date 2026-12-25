import OMAReductions.R_oeis_a020700_R2

-- Step oeis-a020700.R2.H2: hypothesis H2 of reduction oeis-a020700.R2
-- Credit: @vavo
-- H2 := ∀ {a r : ℕ}, a.Prime → 0 < r →     (3*a*r).primeFactorsList.sum = 3 + a + r.primeFactorsList.sum

theorem OMA.solution : OMA.R_oeis_a020700_R2.H2 := by
  intro a r ha hr
  have h3 : Nat.Prime 3 := by decide
  rw [(Nat.perm_primeFactorsList_mul (mul_ne_zero h3.ne_zero ha.ne_zero) hr.ne').sum_eq,
    List.sum_append, (Nat.perm_primeFactorsList_mul h3.ne_zero ha.ne_zero).sum_eq,
    List.sum_append, Nat.primeFactorsList_prime h3, Nat.primeFactorsList_prime ha]
  simp
