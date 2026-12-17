import Mathlib

/-!
# Multipliers with nontrivial positive Collatz cycles

Ivan Borisyuk asks whether 5 and 181 are the only positive multipliers for
which the generalized Collatz map has a cycle different from {1} in the list
of odd entries. In the original map this means that some odd entry greater
than 1 returns after a positive number of steps. A cycle may also contain 1,
as the example with odd entries 1 and 3 for multiplier 5 does.

Source: https://mathoverflow.net/questions/456471/extended-collatz-conjecture
Credit: @rautej1
-/

namespace OMA.S_mo_456471

/-- One step of the generalized Collatz map with multiplier x. -/
def step (x n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else x * n + 1

/-- Some odd positive integer greater than 1 belongs to a cycle. -/
def hasNontrivialCycle (x : ℕ) : Prop :=
  ∃ n : ℕ, 1 < n ∧ Odd n ∧ ∃ t : ℕ, 0 < t ∧ (step x)^[t] n = n

/-- Are 5 and 181 exactly the positive multipliers with such a cycle? -/
theorem main : ∀ x : ℕ, 0 < x → (hasNontrivialCycle x ↔ x = 5 ∨ x = 181) := by
  sorry

end OMA.S_mo_456471
