import OMAStatements.S_oeis_a185091

-- Reduction oeis-a185091.R1: finite range up to 400 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a185091_R1

open OMA.S_oeis_a185091

/-- Finite range (2 <= n <= 400). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 400 → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

/-- Open tail (beyond 400). -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185091.main := by
  intro h1 h2 n h2n
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n h2n h

end OMA.R_oeis_a185091_R1
