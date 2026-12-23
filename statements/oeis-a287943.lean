import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A287943: prime array by integer averages

Source: https://oeis.org/A287943

The source specifies a recursive array, not a separate conjecture about its
first column. The statement below makes its use of an infinite array
explicit: every row and column must exist and satisfy the defining rule.
We use zero-based indices, so `T 0 0` is the source's `T(1, 1)`.
-/

namespace OMA.S_oeis_a287943

/-- Exactly the adjacent pairs retained by the source's rule. -/
def eligible (row : ℕ → ℕ) (j : ℕ) : Bool :=
  (row j + row (j + 1)) % 2 == 0

/-- The position at index c in the increasing list of eligible positions. -/
def IsSelected (row : ℕ → ℕ) (c j : ℕ) : Prop :=
  eligible row j = true ∧ ((List.range j).filter (eligible row)).length = c

theorem main :
    ∃ T : ℕ → ℕ → ℕ,
      (∀ c : ℕ, T 0 c = Nat.nth Nat.Prime c) ∧
      (∀ r c : ℕ, ∃ j : ℕ, IsSelected (T r) c j ∧
        T (r + 1) c = (T r j + T r (j + 1)) / 2) := by
  sorry

end OMA.S_oeis_a287943
