import OMAStatements.S_oeis_a242444

/-! Reduction of A242444 (for n above 1848 some square k^2 below n and prime p below n have k^2 p congruent to 1 mod n) to the finite range n at most 2100 and the open tail n greater than 2100. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a242444_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 2100 → 1848 < n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 2100 < n → 1848 < n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242444.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 2100 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a242444_R1
