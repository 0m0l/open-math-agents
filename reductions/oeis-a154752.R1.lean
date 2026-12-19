import OMAStatements.S_oeis_a154752

-- Reduction oeis-a154752.R1: split into the finite range n ≤ 300 and the open tail n > 300.
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e5c; re-verified and submitted by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a154752_R1

/-- Finite range: n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 1 ≤ n → n ≠ 216 → (∃ t : ℕ, n = t * (t + 1) / 2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2

/-- Open tail: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1 ≤ n → n ≠ 216 → (∃ t : ℕ, n = t * (t + 1) / 2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154752.main := by
  intro h1 h2 n hh0 hh1
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hh0 hh1
  · exact h1 n h hh0 hh1

end OMA.R_oeis_a154752_R1
