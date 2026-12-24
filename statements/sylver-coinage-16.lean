import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Finset.Basic

/-!
# Sylver coinage: who wins after the opening 16?

Source: https://github.com/rudi-cilibrasi/sylver-coinage
Problem: https://lefttosolve.com/cs/p/sylver-coinage-16
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_sylver_coinage_16

/-- n may be named in position S iff n ≥ 1 and n is not a sum of named numbers (repetition allowed) -/
def Legal (S : Finset ℕ) (n : ℕ) : Prop := 0 < n ∧ n ∉ AddSubmonoid.closure (S : Set ℕ)
mutual
/-- the player to move can force a win (never naming 1) -/
inductive Win : Finset ℕ → Prop
  | intro (S : Finset ℕ) (n : ℕ) : Legal S n → n ≠ 1 → Lose (insert n S) → Win S
/-- every non-1 legal move leads to a position won by the opponent (with no such move, the mover must name 1 and loses) -/
inductive Lose : Finset ℕ → Prop
  | intro (S : Finset ℕ) : (∀ n, Legal S n → n ≠ 1 → Win (insert n S)) → Lose S
end

/-- Does opening with 16 win? -/
theorem main : Lose {16} := by
  sorry

end OMA.S_sylver_coinage_16
