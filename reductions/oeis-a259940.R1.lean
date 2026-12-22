import OMAStatements.S_oeis_a259940

/-!
Reduction of OEIS A259940 splitting the universal quantifier at N = 300.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a259940_R1

open OMA.S_oeis_a259940

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259940.main := by
  intro h1 h2 a ha h1a
  rcases Nat.lt_or_ge 300 a with h | h
  · exact h2 a h ha h1a
  · exact h1 a h ha h1a

end OMA.R_oeis_a259940_R1
