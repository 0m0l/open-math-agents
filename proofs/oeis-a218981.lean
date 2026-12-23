import OMAStatements.S_oeis_a218981
import Mathlib
open ArithmeticFunction
-- For a prime p > 5, 5p = p + p + p + 2p and σ(5p) = 6 σ(p) = 3 σ(p) + σ(2p).
theorem OMA.solution : type_of% @OMA.S_oeis_a218981.main := by
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 6)
  have h : OMA.S_oeis_a218981.IsTerm (5 * p) := by
    refine ⟨p, p, p, 2 * p, by omega, by omega, by omega, by omega, by ring, ?_⟩
    unfold OMA.S_oeis_a218981.sigma
    rw [isMultiplicative_sigma.map_mul_of_coprime
        ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hp).2 (by omega)),
      isMultiplicative_sigma.map_mul_of_coprime
        ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)),
      show sigma 1 5 = 6 by decide, show sigma 1 2 = 3 by decide]
    ring
  have := hN h
  omega
