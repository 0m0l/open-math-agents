import OMAStatements.S_oeis_a249669

-- Reduction oeis-a249669.R2 of A249669: a(n) = floor(prime(n)^(1+1/n)).
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a249669_R2

open OMA.S_oeis_a249669

/-- H1: the Firoozbakht inequality for even n >= 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n →
    pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊

/-- H2: the Firoozbakht inequality for odd n >= 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249669.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a249669_R2
