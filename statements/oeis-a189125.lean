import Mathlib

/-!
# Counterexamples to Guy's conjecture on the integer complexity of primes

Source: https://oeis.org/A189125 (lefttosolve: https://lefttosolve.com/p/oeis-a189125)

The integer complexity `‖n‖` (OEIS A005245) of a positive integer `n` is the least number of
`1`s needed to represent `n` using addition, multiplication, and parentheses.

In section F26 of *Unsolved Problems in Number Theory* (UPINT), Richard K. Guy conjectured that
`‖p‖ = ‖p - 1‖ + 1` for every prime `p`. Because `‖n‖ ≤ ‖n - 1‖ + 1` always holds for `n ≥ 2`,
counterexamples to this conjecture are primes `p` satisfying `‖p‖ < ‖p - 1‖ + 1` (OEIS A189125).
This file formalizes the existence of such a counterexample.

Conventions:
* `Expr` is the inductive type of arithmetic expressions built from `1`, `+`, and `*`
  (parentheses are represented by the tree structure).
* `Expr.eval` is the value of an expression and `Expr.ones` is the number of `1`s it uses.
* `complexity n` is `sInf {k | ∃ e : Expr, e.eval = n ∧ e.ones = k}`, which equals A005245(n)
  for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a189125

/-- Arithmetic expressions built from the constant `1` with `+` and `*`. -/
inductive Expr : Type
  | one : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

/-- The natural-number value evaluated by an expression. -/
def Expr.eval : Expr → ℕ
  | .one => 1
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

/-- The number of `1`s occurring in an expression. -/
def Expr.ones : Expr → ℕ
  | .one => 1
  | .add a b => a.ones + b.ones
  | .mul a b => a.ones + b.ones

/-- Integer complexity (OEIS A005245): the least number of `1`s in an expression evaluating to `n`. -/
noncomputable def complexity (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ e : Expr, e.eval = n ∧ e.ones = k}

/-- There exists a prime `p` with `‖p‖ < ‖p - 1‖ + 1`, disproving Guy's conjecture from UPINT F26. -/
theorem main :
    ∃ p : ℕ, Nat.Prime p ∧ complexity p < complexity (p - 1) + 1 := by
  sorry

end OMA.S_oeis_a189125
