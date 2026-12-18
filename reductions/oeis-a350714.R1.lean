import OMAStatements.S_oeis_a350714

-- Reduction oeis-a350714.R1 of A350714: 4-3-2 conjecture split at n = 200.
-- Credit: @gblacher2

namespace OMA.R_oeis_a350714_R1

/-- Finite range: every natural number n <= 200 satisfies m^12 * n = x^4 + y^3 + z^2 for some m > 0. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 12 * n = x ^ 4 + y ^ 3 + z ^ 2

/-- Open tail: every natural number n > 200 satisfies m^12 * n = x^4 + y^3 + z^2 for some m > 0. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 12 * n = x ^ 4 + y ^ 3 + z ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350714.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a350714_R1
