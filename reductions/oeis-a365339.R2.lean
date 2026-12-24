import OMAStatements.S_oeis_a365339

-- Reduction oeis-a365339.R2 of A365339: Length of the longest subsequence of 1,...,n on which the Euler totient function phi A000010 is nondecreasing.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a365339_R2

open OMA.S_oeis_a365339

/-- H1: the equality g n = pi n + 64 for even n >= 31957. -/
def H1 : Prop :=
  ∀ n : ℕ, 31957 ≤ n → Even n → g n = Nat.primeCounting n + 64

/-- H2: the equality g n = pi n + 64 for odd n >= 31957. -/
def H2 : Prop :=
  ∀ n : ℕ, 31957 ≤ n → Odd n → g n = Nat.primeCounting n + 64

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365339.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a365339_R2
