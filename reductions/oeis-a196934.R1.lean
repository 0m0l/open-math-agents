import OMAStatements.S_oeis_a196934

/-!
Reduction oeis-a196934.R1: every prime p > 11 is the centre of a prime progression p - 6k, p, p + 6k; split at 500.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a196934_R1

open OMA.S_oeis_a196934

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 500 → p.Prime → 11 < p → ∃ k : ℕ, 0 < k ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime → 11 < p → ∃ k : ℕ, 0 < k ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196934.main := by
  intro h1 h2 p hp h11
  rcases Nat.lt_or_ge 500 p with h | h
  · exact h2 p h hp h11
  · exact h1 p h hp h11

end OMA.R_oeis_a196934_R1
