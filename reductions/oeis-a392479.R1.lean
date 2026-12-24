import OMAStatements.S_oeis_a392479

/-!
Reduction oeis-a392479.R1: every prime is p^3 - 2q with p, q prime, split at 500.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a392479_R1

open OMA.S_oeis_a392479

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 500 → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q

def H2 : Prop :=
  ∀ r : ℕ, 500 < r → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392479.main := by
  intro h1 h2 r hr
  rcases Nat.lt_or_ge 500 r with h | h
  · exact h2 r h hr
  · exact h1 r h hr

end OMA.R_oeis_a392479_R1
