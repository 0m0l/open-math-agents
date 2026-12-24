import OMAStatements.S_oeis_a307368

-- Reduction oeis-a307368.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a307368_R1

/-- The statement for `a ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ a : ℕ, a ≤ 300 → 0 < a → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1

/-- The statement for `300 < a` (the open tail). -/
def H2 : Prop := ∀ a : ℕ, 300 < a → 0 < a → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307368.main := by
  intro h1 h2 a
  rcases Nat.lt_or_ge 300 a with h | h
  · exact h2 a h
  · exact h1 a h

end OMA.R_oeis_a307368_R1
