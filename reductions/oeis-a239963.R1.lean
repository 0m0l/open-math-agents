import OMAStatements.S_oeis_a239963

-- Reduction oeis-a239963.R1 of A239963: Number of triangular numbers below prime(n) which are also primitive roots modulo prime(n).
-- Credit: @gblacher2
-- H1: every prime 3 < p ≤ 3000 has a triangular primitive root below p (finite range).
-- H2: the same for every prime p > 3000 (open tail).

namespace OMA.R_oeis_a239963_R1

open OMA.S_oeis_a239963

/-- Finite range: primes 3 < p ≤ 3000. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ 3000 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

/-- Open tail: primes p > 3000. -/
def H2 : Prop :=
  ∀ p : ℕ, 3000 < p → Nat.Prime p → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239963.main := by
  intro h1 h2 p hp h3
  rcases Nat.lt_or_ge 3000 p with h | h
  · exact h2 p h hp h3
  · exact h1 p hp h3 h

end OMA.R_oeis_a239963_R1
