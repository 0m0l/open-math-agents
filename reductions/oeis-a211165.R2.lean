import OMAStatements.S_oeis_a211165

-- Reduction oeis-a211165.R2 of A211165: Number of ways to write n as the sum of a prime p with p-1 and p+1 both practical, a prime q with q+2 also prime, and a Fibonacci 
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a211165_R2

open OMA.S_oeis_a211165

/-- H1: the conjecture for even n > 5. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → Even n → 0 < a n

/-- H2: the conjecture for odd n > 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211165.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a211165_R2
