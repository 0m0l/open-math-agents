import FormalConjectures.Wikipedia.SternPrime

/-!
# Reduction of “finitely many Stern primes” to their explicit classification
Credit: @

`isSternPrime_iff` is the stronger conjecture that the only Stern primes are
`2, 3, 17, 137, 227, 977, 1187, 1493`.  It immediately implies that the set of Stern primes
is finite: it is contained in that explicit eight-element set.

`H1` is the classification, `H2` the deduction of finiteness from it.  Proving `H1` closes
the problem; `H2` only uses that a subset of a finite set is finite.
-/

open SternPrime

namespace OMA.R_SternPrime_stern_primes_finite_R1

/-- The stronger statement: the full list of Stern primes is
`2, 3, 17, 137, 227, 977, 1187, 1493`. -/
def H1 : Prop :=
  ∀ q : ℕ, IsSternPrime q ↔ q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

/-- A classification by an explicit finite list makes the set finite. -/
def H2 : Prop :=
  (∀ q : ℕ, IsSternPrime q ↔ q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)) →
    {q : ℕ | IsSternPrime q}.Finite

theorem main : H1 → H2 → type_of% @SternPrime.stern_primes_finite := by
  intro h1 h2
  exact h2 h1

end OMA.R_SternPrime_stern_primes_finite_R1
