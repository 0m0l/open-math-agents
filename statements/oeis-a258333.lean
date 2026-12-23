import Mathlib

/-!
# The next-prime slice of OEIS A258333 decreases

Source: https://oeis.org/A258333

Hasler asks whether the number of primitive weird numbers of the form
`2^k * p * q` increases when `p` is the least prime above `2^(k+1)`.
The claim below gives a strict decrease at consecutive exponents.
The entry itself supplies exceptions to the separate observation about gaps
when the larger prime is fixed.
-/

namespace OMA.S_oeis_a258333

/-- A weird number is abundant and has no representation by distinct proper divisors. -/
def Weird (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d ∧
  ∀ s : Finset ℕ, s ⊆ n.properDivisors → (∑ d ∈ s, d) ≠ n

/-- A primitive weird number is weird and has no weird proper divisor. -/
def PrimitiveWeird (n : ℕ) : Prop :=
  Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Weird d

/-- The strict next prime above a threshold. -/
def NextPrimeAbove (b p : ℕ) : Prop :=
  b < p ∧ p.Prime ∧ ∀ r : ℕ, b < r → r < p → ¬ r.Prime

/-- The larger primes contributing to the specified slice. -/
def slice (k p : ℕ) : Set ℕ :=
  {q | p < q ∧ q.Prime ∧ PrimitiveWeird (2 ^ k * p * q)}

theorem main :
    NextPrimeAbove (2 ^ (11 + 1)) 4099 ∧
    NextPrimeAbove (2 ^ (12 + 1)) 8209 ∧
    (slice 11 4099).Finite ∧ (slice 12 8209).Finite ∧
    (slice 12 8209).ncard < (slice 11 4099).ncard := by sorry

end OMA.S_oeis_a258333
