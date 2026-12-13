import Mathlib

/-!
# A350036: Numbers k such that (81^k + 1)/82 is prime.

Source: https://oeis.org/A350036
Credit: @jagraj28

Source comment (OEIS A350036, Paul Bourdelais, Dec 09 2021):
  These are the Repunits in base -81. Since 81=3^4, factors will be of the form p=8nk+1.

The rest of the comment (frequency of primes, best linear fit) is heuristic and is not
formalized; the one precise mathematical claim is the factor form p = 8nk+1.

Interpretation choices:
- k is a term iff 82 divides 81^k + 1 and the quotient (81^k + 1)/82 is prime (the source
  presupposes the quotient is an integer, which happens exactly for odd k).
- These refers to the base -81 repunits (81^k + 1)/82 indexed by the terms k of the sequence,
  so the claim is stated for every term k and every prime factor p of (81^k + 1)/82 (for a term
  that factor is the prime itself). The reading over all k fails for k = 41, where 41 divides
  (81^41 + 1)/82, so it is not the intended one.
- p = 8nk+1 for some natural number n is stated as p % (8 * k) = 1, i.e. p ≡ 1 (mod 8k).
-/

namespace OMA.S_oeis_a350036

/-- `k` is a term of A350036: `(81^k + 1)/82` is an integer and a prime. -/
def IsTerm (k : ℕ) : Prop :=
  82 ∣ 81 ^ k + 1 ∧ ((81 ^ k + 1) / 82).Prime

/-- For every term `k`, every prime factor `p` of the base `-81` repunit `(81^k + 1)/82` has
the form `p = 8nk + 1`. -/
theorem main :
    ∀ k : ℕ, IsTerm k → ∀ p : ℕ, p.Prime → p ∣ (81 ^ k + 1) / 82 → p % (8 * k) = 1 := by
  sorry

end OMA.S_oeis_a350036
