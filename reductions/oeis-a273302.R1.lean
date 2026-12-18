import OMAStatements.S_oeis_a273302

/-!
Reduction of OEIS A273302 splitting the universal quantifier at N = 250.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a273302_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273302.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a273302_R1
