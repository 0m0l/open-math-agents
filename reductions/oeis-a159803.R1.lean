import OMAStatements.S_oeis_a159803

-- Reduction oeis-a159803.R1: finite range m ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a159803_R1

open OMA.S_oeis_a159803

/-- The statement for all m up to 300. -/
def H1 : Prop := ∀ m : ℕ, m ≤ 300 → 1 ≤ m → 1 ≤ a m

/-- The statement for all m above 300. -/
def H2 : Prop := ∀ m : ℕ, 300 < m → 1 ≤ m → 1 ≤ a m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159803.main := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 300 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a159803_R1
