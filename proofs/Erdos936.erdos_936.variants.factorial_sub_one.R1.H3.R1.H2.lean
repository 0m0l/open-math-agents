import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1

-- Step Erdos936.erdos_936.variants.factorial_sub_one.R1.H3.R1.H2: hypothesis H2 of reduction Erdos936.erdos_936.variants.factorial_sub_one.R1.H3.R1
-- Credit: @tox5tox5

/-!
The primes of `x * y` are the union of the primes of `x` and of `y`, so the product over them is the
product over `x`'s primes times the product over `y`'s primes, divided by the product over the
common primes (which is at least 1).
-/

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1.H2 := by
  intro x y hx hy
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
