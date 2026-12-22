import FormalConjectures.OEIS.«104320»

-- Reduction OeisA104320.conjecture.R2 of Number of zeros in ternary representation of $2^n$
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_OeisA104320_conjecture_R2

open OeisA104320

/-- H1: the conjecture a n > 0 for even n > 15. -/
def H1 : Prop :=
  ∀ n : ℕ, 15 < n → Even n → 0 < a n

/-- H2: the conjecture a n > 0 for odd n > 15. -/
def H2 : Prop :=
  ∀ n : ℕ, 15 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OeisA104320.conjecture := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_OeisA104320_conjecture_R2
