import OMAStatements.S_oeis_a091592

-- Reduction oeis-a091592.R1: finite range up to 400 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a091592_R1

/-- Finite range (122 < n <= 400). -/
def H1 : Prop :=
  ∀ n : ℕ, 122 < n → n ≤ 400 → ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime

/-- Open tail (beyond 400). -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ P : ℕ, n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091592.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a091592_R1
