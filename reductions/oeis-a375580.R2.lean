import OMAStatements.S_oeis_a375580

-- Reduction oeis-a375580.R2 of A375580: a(n) is the number of partitions n = x + y + z of positive integers such that x*y*z is a perfect cube.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a375580_R2

open OMA.S_oeis_a375580

/-- H1: the conjecture 0 < a n for even n > 176. -/
def H1 : Prop :=
  ∀ n : ℕ, 176 < n → Even n → 0 < a n

/-- H2: the conjecture 0 < a n for odd n > 176. -/
def H2 : Prop :=
  ∀ n : ℕ, 176 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375580.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a375580_R2
