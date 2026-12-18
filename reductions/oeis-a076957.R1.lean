import OMAStatements.S_oeis_a076957

/-!
# Reduction oeis-a076957.R1: the two halves of the conjecture of A076957

A076957(n) is the least `k` with exactly `n` primes strictly between `k^2` and `(k + 1)^2`. The
entry conjectures that `a(1)` does not exist while `a(n)` exists for every `n ≥ 2`. The target is
the conjunction of these two claims, so it is split into exactly those two.

* `H1`: no `k ≥ 1` has exactly one prime between its square and the next square.
* `H2`: every `n ≥ 2` occurs as the number of primes between `k^2` and `(k + 1)^2` for some `k ≥ 1`.

The first hypothesis says nothing about the values `n ≥ 2` and the second nothing about the value
`1`, so neither implies the other.
-/

namespace OMA.R_oeis_a076957_R1

open OMA.S_oeis_a076957

/-- Exactly one prime between consecutive squares never happens. -/
def H1 : Prop := ¬ ∃ k : ℕ, 1 ≤ k ∧ c k = 1

/-- Every integer `n ≥ 2` is the number of primes between some pair of consecutive squares. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ c k = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076957.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a076957_R1
