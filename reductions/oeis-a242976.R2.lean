import OMAStatements.S_oeis_a242976

-- Reduction oeis-a242976.R2 of A242976: Number of ways to write n = i + j + k with 0 < i <= j <= k such that prime(i) mod i, prime(j) mod j and prime(k) mod k are all tri
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a242976_R2

open OMA.S_oeis_a242976

/-- H1: the conjecture 0 < a n for even n > 2. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → 0 < a n

/-- H2: the conjecture 0 < a n for odd n > 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242976.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a242976_R2
