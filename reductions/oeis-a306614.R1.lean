import OMAStatements.S_oeis_a306614

-- Reduction oeis-a306614.R1: finite range n ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a306614_R1


/-- The statement for all n up to 300. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 0 < n → ¬ 8 ∣ n → ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧ (n : ℤ) = w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 + (z * (5 * z + 1) / 2) ^ 2

/-- The statement for all n above 300. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < n → ¬ 8 ∣ n → ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧ (n : ℤ) = w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 + (z * (5 * z + 1) / 2) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306614.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a306614_R1
