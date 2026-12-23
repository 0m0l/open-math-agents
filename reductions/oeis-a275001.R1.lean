import OMAStatements.S_oeis_a275001

/-! Reduction of A275001 (every n above 23 is a sum of at most eight squares of primes) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a275001_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 23 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 23 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275001.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a275001_R1
