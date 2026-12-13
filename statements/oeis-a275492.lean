import Mathlib

/-!
# A275492: Number of primitive weird numbers (A002975) between 10^n and 10^(n+1).

Source: https://oeis.org/A275492

Conjecture (stated on the OEIS page): There are infinitely many primitive weird numbers (A002975).

Definitions:
- A positive integer `n` is abundant if the sum of its proper divisors exceeds `n`.
- A positive integer `n` is semiperfect (pseudoperfect) if it equals the sum of some subset
  of its proper divisors.
- A weird number is an abundant number that is not semiperfect.
- A primitive weird number is a weird number none of whose proper divisors is weird.
-/

namespace OMA.S_oeis_a275492

/-- A natural number `n` is abundant if the sum of its proper divisors strictly exceeds `n`.
Note that `0` and `1` have no proper divisors and are therefore not abundant. -/
def IsAbundant (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d

/-- A natural number `n` is semiperfect (pseudoperfect) if it equals the sum of some subset
of its proper divisors. -/
def IsSemiperfect (n : ℕ) : Prop :=
  ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = n

/-- A natural number `n` is weird if it is abundant and not semiperfect. -/
def IsWeird (n : ℕ) : Prop :=
  IsAbundant n ∧ ¬ IsSemiperfect n

/-- A natural number `n` is a primitive weird number (A002975) if it is weird and none of its
proper divisors is weird. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  IsWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d

theorem main : Set.Infinite {n : ℕ | IsPrimitiveWeird n} := by
  sorry

end OMA.S_oeis_a275492
