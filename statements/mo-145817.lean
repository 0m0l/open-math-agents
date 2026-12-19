import Mathlib

/-!
# The twin prime conjecture

Source: https://mathoverflow.net/questions/145817
Credit: @King-ty

The source states that Zhang's bounded-gap parameter can conjecturally be taken
to be `2`, and identifies this as the twin prime conjecture. We state the usual
unbounded formulation directly.
-/

namespace OMA.S_mo_145817

/-- The twin prime conjecture: there are arbitrarily large primes `p` such that
`p + 2` is also prime. -/
theorem main : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  sorry

end OMA.S_mo_145817
