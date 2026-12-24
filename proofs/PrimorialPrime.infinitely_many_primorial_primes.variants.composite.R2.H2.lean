import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2.H2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.kthPrimorial_succ, pow_succ]
    exact Nat.mul_le_mul ih ((by omega : 2 ≤ n + 2).trans (Nat.add_two_le_nth_prime n))
