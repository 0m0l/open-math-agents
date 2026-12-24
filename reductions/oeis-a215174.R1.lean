import OMAStatements.S_oeis_a215174

-- Reduction oeis-a215174.R1 of A215174: a(n) is the least term of A214723 having n different prime divisors, or 0 if no such term exists.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a215174_R1

open OMA.S_oeis_a215174

/-- Every level is attained: the least term with `n` distinct prime divisors exists and is positive. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n

/-- For `n ≥ 3`, the least term with `n` distinct prime divisors is divisible by `10`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → a n % 10 = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215174.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a215174_R1
