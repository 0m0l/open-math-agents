import OMAStatements.S_oeis_a055078

/-! Reduction of A055078 (every n is a sum of at most four terms (p^2 - 1)/24 with p a prime at least 5) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a055078_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055078.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a055078_R1
