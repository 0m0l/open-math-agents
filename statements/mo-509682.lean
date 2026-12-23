import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Is there a natural metric on the space of proofs of a fixed proposition that captures "strategic similarity"?

Source: https://mathoverflow.net/questions/509682 (question body, unanswered).
Credit: @yhay81

As a motivating example of a theorem with multiple distinct proof strategies, the question cites
the infinitude of primes via the factorial construction `p! + 1`.

We state the quantitative factorial bound underlying this construction: for every natural number
`n : ℕ`, there exists a prime `q : ℕ` satisfying `n < q` and `q ≤ n ! + 1` (in particular,
there are infinitely many primes).

Not stated here: Euler's product formula, Furstenberg's topological proof, Kummer's Fermat-number
argument, Curry-Howard proof terms, or the open question on a natural metric capturing strategic
similarity of proofs.
-/

namespace OMA.S_mo_509682

/-- For every natural number `n`, there exists a prime `q` with `n < q ≤ n! + 1`. -/
theorem main : ∀ n : ℕ, ∃ q : ℕ, Nat.Prime q ∧ n < q ∧ q ≤ n.factorial + 1 := by
  sorry

end OMA.S_mo_509682
