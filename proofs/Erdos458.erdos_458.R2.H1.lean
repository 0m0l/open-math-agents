import OMAReductions.R_Erdos458_erdos_458_R2

-- Step Erdos458.erdos_458.R2.H1: hypothesis H1 of reduction Erdos458.erdos_458.R2
-- Credit: @koolkao
-- The first two primes are 2 and 3, so the claim reads lcm(1, 2) < 2 * lcm(1, 2), i.e. 2 < 4.

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R2.H1 := by
  unfold OMA.R_Erdos458_erdos_458_R2.H1
  have hP : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  rw [hP, zero_add, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  decide
