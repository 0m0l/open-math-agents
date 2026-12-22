import OMAStatements.S_oeis_a275299

-- Reduction oeis-a275299.R2 of A275299: Number of ordered ways to write n as x^3 + y^2 + z^2 + w^2 with x + y - z a square, where x,y,z,w are nonnegative integers with y 
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the universal n-range by parity.

namespace OMA.R_oeis_a275299_R2

open OMA.S_oeis_a275299

/-- H1: the full conjecture for even n. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 →
    n ∈ ({0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743, 764, 1471, 2759} : Finset ℕ))

/-- H2: the full conjecture for odd n. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 →
    n ∈ ({0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743, 764, 1471, 2759} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275299.main := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a275299_R2
