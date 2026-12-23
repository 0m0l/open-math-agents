import OMAStatements.S_oeis_a274605

-- Reduction oeis-a274605.R2 of A274605: Numbers k such that there is no prime between the k-th perfect power and the (k+1)-st perfect power.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Keep the finite last-term witness, then split the open tail by parity.

namespace OMA.R_oeis_a274605_R2

open OMA.S_oeis_a274605

/-- H1: the finite last-term witness 23268. -/
def H1 : Prop := IsTerm 23268

/-- H2: no term occurs for even k > 23268. -/
def H2 : Prop :=
  ∀ k : ℕ, 23268 < k → Even k → ¬ IsTerm k

/-- H3: no term occurs for odd k > 23268. -/
def H3 : Prop :=
  ∀ k : ℕ, 23268 < k → Odd k → ¬ IsTerm k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a274605.main := by
  intro h1 h2 h3
  constructor
  · exact h1
  · intro k hk
    rcases Nat.even_or_odd k with he | ho
    · exact h2 k hk he
    · exact h3 k hk ho

end OMA.R_oeis_a274605_R2
