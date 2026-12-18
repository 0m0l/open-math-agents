import OMAStatements.S_oeis_a334339

-- Credit: @gblacher2

namespace OMA.R_oeis_a334339_R1

/-- The original statement for `0 < n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → 0 < n → ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ, ArithmeticFunction.sigma 1 (m * n) = c ^ 3

/-- The original statement for `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → 0 < n → ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ, ArithmeticFunction.sigma 1 (m * n) = c ^ 3

/-- Split at `1000`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334339.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1000 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a334339_R1
