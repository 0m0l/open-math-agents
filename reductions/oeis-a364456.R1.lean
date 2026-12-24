import OMAStatements.S_oeis_a364456

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a364456.R1: distinct primes with a prime product-minus-term: coverage and the previous prime

A364456 starts `a(1) = 5` and takes the least prime `p` not used earlier such that
`a(1) * ... * a(n-1) - p` is prime; the offset is 1. The entry states two conjectures.

* `H1`: every prime occurs in the sequence.
* `H2`: for `n > 1`, `f(n) - a(n)` is the largest prime strictly below `f(n) - 1`, where
  `f(n) = a(1) * ... * a(n-1)`.

`H1` says the sequence is infinite and covers all primes; `H2` says the greedy choice always lands on
the previous prime of `f(n) - 1`. Neither implies the other, and `main` is their conjunction.
-/

namespace OMA.R_oeis_a364456_R1

open OMA.S_oeis_a364456

/-- Every prime occurs in the sequence. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- The term is the largest prime strictly below f(n) - 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsGreatest {q : ℕ | q.Prime ∧ q < f n - 1} (f n - a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364456.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a364456_R1
