import Mathlib

/-!
# OEIS A351259: large starting values with a small terminal prime

Source: https://oeis.org/A351259 and https://oeis.org/A351255
Credit: @shingokmg

We read “large numbers with high exponents” as allowing arbitrary lower bounds
on the starting value and on the largest exponent in its prime factorization.
“Small prime” means a prime bounded uniformly over those starting values.
The source gives 5 and 7 as examples of small terminal primes.
-/

namespace OMA.S_oeis_a351259

def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors, n.factorization q * (n / q)

/-- Membership in A351255, without its ordering by primorial indices. -/
def isStartingValue (n : ℕ) : Prop :=
  0 < n ∧ ∃ k : ℕ, 0 < k ∧ (arithmeticDerivative^[k]) n = 0

def reachesFirstPrime (n p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, (arithmeticDerivative^[k]) n = p ∧
    ∀ j < k, 1 < (arithmeticDerivative^[j]) n ∧ ¬ ((arithmeticDerivative^[j]) n).Prime

theorem main : ∃ bound : ℕ, ∀ lower exponent : ℕ,
    ∃ n p q : ℕ, isStartingValue n ∧ lower < n ∧ q.Prime ∧
      exponent < n.factorization q ∧ p ≤ bound ∧ reachesFirstPrime n p := by
  sorry

end OMA.S_oeis_a351259
