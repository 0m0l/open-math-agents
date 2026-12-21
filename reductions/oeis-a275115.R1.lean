import OMAStatements.S_oeis_a275115

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275115.R1: the nonsquare differences split into exhaustiveness and the eleven witnesses

A275115(n) is the least prime of the form `x^2 + n*y^2` with `x, y > 0`. The entry observes that the
differences `a(n) - n` are mostly perfect squares, that the nonsquare ones found are
`24, 132, 258, 1032, 1167, 1518, 2103, 2472, 2652, 2706, 5793` (first occurring at
`n = 5, 41, 59, 341, 314, 479, 626, 749, 881, 755, 1784`), and conjectures that this list is
complete. The target states the conjecture as the equality of the set of nonsquare values `p - n`
(with `IsLeast (S n) p`, so `p` is `a(n)` whenever `S n` is nonempty) with the Finset `known`.

The two inclusions:

* `H1` (no others): every nonsquare `a(n) - n` is one of the eleven. This quantifies over all `n` and
  is the exhaustive half; the arithmetic here is about which primes `x^2 + n*y^2` can be least for a
  given `n`, so nothing finite is being assumed.
* `H2` (the eleven witnesses): each of the eleven listed values really occurs as `a(n) - n` for some
  `n`. This half is a finite verification with explicit witnesses (the eleven `n` above), and it
  covers the `known` side of the equality, including the `IsSquare` condition that makes the value
  nonsquare.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a275115_R1

open OMA.S_oeis_a275115

/-- No nonsquare difference is missing from the list: the exhaustive half. -/
def H1 : Prop :=
  {d : ℕ | ∃ n p : ℕ, 1 ≤ n ∧ IsLeast (S n) p ∧ d = p - n ∧ ¬ IsSquare d} ⊆ (known : Set ℕ)

/-- Each of the eleven listed values occurs as a nonsquare difference: the witness half. -/
def H2 : Prop :=
  (known : Set ℕ) ⊆ {d : ℕ | ∃ n p : ℕ, 1 ≤ n ∧ IsLeast (S n) p ∧ d = p - n ∧ ¬ IsSquare d}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275115.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a275115_R1
