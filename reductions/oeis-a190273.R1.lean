import OMAStatements.S_oeis_a190273

-- Reduction oeis-a190273.R1: split into the finite range p ≤ 300 and the open tail p > 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a190273_R1

/-- Finite range: p ≤ 300. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 2 < p → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1

/-- Open tail: p > 300. -/
def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 2 < p → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190273.main := by
  intro h1 h2 p hh0 hh1
  rcases Nat.lt_or_ge 300 p with h | h
  · exact h2 p h hh0 hh1
  · exact h1 p h hh0 hh1

end OMA.R_oeis_a190273_R1
