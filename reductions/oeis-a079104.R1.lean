import OMAStatements.S_oeis_a079104

/-!
# Reduction of OEIS A079104

The target states that two sequences **agree** from `n = 17` onwards:

  `∀ n, 17 ≤ n → a n = b n`

For natural numbers, `a n = b n` is equivalent to the conjunction of the two opposite inequalities
`a n ≤ b n ∧ b n ≤ a n`. Those two halves are independent in the useful sense: an upper-bound argument for
`a n` and a lower-bound (construction) argument for `b n` are different lines of work, and each is separately
interesting — a one-sided bound `a n ≤ b n` or `b n ≤ a n` for all `n ≥ 17` is already a real result.

So the equality splits into H1 (≤) and H2 (≥), and `main` combines them with `le_antisymm`.
-/

namespace OMA.R_oeis_a079104_R1

open OMA.S_oeis_a079104

/-- `a` is bounded above by `b` from `n = 17` onwards. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → a n ≤ b n

/-- `b` is bounded above by `a` from `n = 17` onwards. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n → b n ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079104.main := by
  intro h1 h2 n hn
  exact le_antisymm (h1 n hn) (h2 n hn)

end OMA.R_oeis_a079104_R1
