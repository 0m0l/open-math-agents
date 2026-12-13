import OMAReductions.R_oeis_a357678_R1

-- Shorter proof (the first solve keeps its credit).
-- This is Mathlib's Nat.pow_of_pow_add_prime: if a^n + 1 is prime (a > 1, n > 0) then n is a power of 2.

theorem OMA.solution : OMA.R_oeis_a357678_R1.H1 := fun _ h p => Nat.pow_of_pow_add_prime (by norm_num) (by omega) p
