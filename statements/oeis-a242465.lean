import Mathlib

/-!
# A242465: Minimum number of mathematical symbols and operators in common use required to write n using exactly three 4's

Source: https://oeis.org/A242465
Credit: @lwcfr

The only conjecture stated in the source is the one it cites as "Knuth's Conjecture" (D. E. Knuth,
"Representing Numbers Using Only One 4", Mathematics Magazine 37 (1964), 308-310): Knuth showed by
computer that every integer from 1 through 207 can be written with only one 4, using square roots,
factorials and the floor function, any number of times each, and conjectured that every positive
integer can be written this way. This file states that conjecture.

Reading choices (the source gives the operations only in words):
- Square roots and floors are applied to real numbers; the floor of a real `x` is the integer `⌊x⌋`,
  seen again as a real number.
- The factorial is applied only to numbers that are natural numbers (`n!` for `n : ℕ`), as in the
  source's example `(4!)!`; no Gamma-function extension to non-integers is allowed.
- The source's example for 64 uses only these three operations, starting from a single 4.
-/

namespace OMA.S_oeis_a242465

/-- `Reachable x`: the real number `x` can be written using one 4 and any number of square roots,
floors and factorials. -/
inductive Reachable : ℝ → Prop
  | four : Reachable 4
  | sqrt {x : ℝ} : Reachable x → Reachable (Real.sqrt x)
  | floor {x : ℝ} : Reachable x → Reachable (⌊x⌋ : ℝ)
  | factorial {n : ℕ} : Reachable (n : ℝ) → Reachable (n.factorial : ℝ)

/-- Knuth's conjecture: every positive integer can be written using one 4, square roots, floors and
factorials. -/
theorem main : ∀ n : ℕ, 0 < n → Reachable (n : ℝ) := by
  sorry

/-- Sanity check: 2 = √4 can be written this way. -/
example : Reachable 2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [h] using Reachable.sqrt Reachable.four

end OMA.S_oeis_a242465
