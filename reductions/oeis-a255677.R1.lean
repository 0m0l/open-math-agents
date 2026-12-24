import OMAStatements.S_oeis_a255677
import Mathlib

open OMA.S_oeis_a255677

/-!
# Reduction R1 for A255677

The conjecture has two parts: a representation statement for rationals `r < 1`
using a sum of two prime-count squares, and a representation statement for
rationals `r > 1` using a difference of two prime-count squares.

This reduction isolates a finite set of small rationals whose representation can
be certified by explicit witnesses:

* `r = 1/2`, witnessed by `m = 5`, `n = 10` (`pi(5) = 3`, `pi(10) = 4`);
* `r = 2/3`, witnessed by `m = 6`, `n = 9` (`pi(6) = 3`, `pi(9) = 4`);
* `r = 3/4`, witnessed by `m = 6`, `n = 8` (`pi(6) = 3`, `pi(8) = 4`).

In each case `3^2 + 4^2 = 5^2`, so the required sum is a square.

`H1` collects these bounded cases. `H2` is the remaining open core: the first
part for all other rationals in `(0, 1)`, together with the full second part.
The theorem `main` splits the first part on whether `r` is one of the three
certified values and otherwise invokes `H2`.
-/

namespace OMA.R_oeis_a255677_R1

/-- Bounded cases `r` in `{1/2, 2/3, 3/4}` of the first part of the conjecture. -/
def H1 : Prop :=
  ∀ r : ℚ, 0 < r → r < 1 → (r = 1 / 2 ∨ r = 2 / 3 ∨ r = 3 / 4) →
    ∃ m n : ℕ, 1 < m ∧ m < n ∧ r = (m : ℚ) / (n : ℚ) ∧
      IsSquare (Nat.primeCounting m ^ 2 + Nat.primeCounting n ^ 2)

/-- Remaining general case: the first part for all other rationals, and the
whole second part of the conjecture. -/
def H2 : Prop :=
  (∀ r : ℚ, 0 < r → r < 1 → ¬ (r = 1 / 2 ∨ r = 2 / 3 ∨ r = 3 / 4) →
    ∃ m n : ℕ, 1 < m ∧ m < n ∧ r = (m : ℚ) / (n : ℚ) ∧
      IsSquare (Nat.primeCounting m ^ 2 + Nat.primeCounting n ^ 2)) ∧
  (∀ r : ℚ, 1 < r → ∃ m n : ℕ, 1 < n ∧ n < m ∧ r = (m : ℚ) / (n : ℚ) ∧
      IsSquare ((Nat.primeCounting m : ℤ) ^ 2 - (Nat.primeCounting n : ℤ) ^ 2))

/-- The finite cases admit explicit witnesses, so `H1` is unconditional. -/
theorem H1_certified : H1 := by
  intro r h0 h1 hr
  rcases hr with h | h | h
  · refine ⟨5, 10, by norm_num, by norm_num, ?_, ?_⟩
    · rw [h]; norm_num
    · rw [show Nat.primeCounting 5 = 3 by decide,
          show Nat.primeCounting 10 = 4 by decide]
      exact ⟨5, by norm_num⟩
  · refine ⟨6, 9, by norm_num, by norm_num, ?_, ?_⟩
    · rw [h]; norm_num
    · rw [show Nat.primeCounting 6 = 3 by decide,
          show Nat.primeCounting 9 = 4 by decide]
      exact ⟨5, by norm_num⟩
  · refine ⟨6, 8, by norm_num, by norm_num, ?_, ?_⟩
    · rw [h]; norm_num
    · rw [show Nat.primeCounting 6 = 3 by decide,
          show Nat.primeCounting 8 = 4 by decide]
      exact ⟨5, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255677.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro r h0 hlt
    by_cases hr : r = 1 / 2 ∨ r = 2 / 3 ∨ r = 3 / 4
    · exact h1 r h0 hlt hr
    · exact h2.1 r h0 hlt hr
  · exact h2.2

end OMA.R_oeis_a255677_R1
