import Mathlib.Order.Lattice.Nat

/-!
# OEIS A189124: Counterexamples to David Wilson's second conjecture on integer complexity

Source: https://oeis.org/A189124 and https://oeis.org/A005245/a005245.c.txt

OEIS A005245 defines the integer complexity `‖n‖` of a positive integer `n` as the minimum
number of `1`s needed to express `n` using only addition, multiplication, and parentheses.
David Wilson's second conjecture on A005245 asserts that for every `n ≥ 2`,
`‖n‖ = min({‖n - 1‖ + 1} ∪ {‖x‖ + ‖y‖ : x, y > 0, x * y = n})`.

OEIS A189124 lists the counterexamples: positive integers `n ≥ 2` such that
`‖n‖ < ‖n - 1‖ + 1` and `‖n‖ < ‖x‖ + ‖y‖` for all positive integers `x, y` with `x * y = n`
(equivalently, all `x, y > 1` with `x * y = n`, since `‖1‖ = 1`).
We formalize the existence of such a counterexample.
-/

namespace OMA.S_oeis_a189124

/-- Expressions formed from ones by addition and multiplication. -/
inductive Expr where
  | one : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

/-- The positive integer represented by an expression. -/
def Expr.value : Expr → ℕ
  | .one => 1
  | .add a b => a.value + b.value
  | .mul a b => a.value * b.value

/-- The number of ones in an expression. -/
def Expr.cost : Expr → ℕ
  | .one => 1
  | .add a b => a.cost + b.cost
  | .mul a b => a.cost + b.cost

/-- A005245, the minimum number of ones required to express a positive integer. -/
noncomputable def complexity (n : ℕ) : ℕ :=
  sInf {k | ∃ e : Expr, e.value = n ∧ e.cost = k}

/-- There exists a counterexample to David Wilson's second conjecture on A005245:
an integer `n ≥ 2` such that `complexity n < complexity (n - 1) + 1` and
`complexity n < complexity x + complexity y` for all positive integers `x, y` with
`x * y = n`. -/
theorem main : ∃ n : ℕ, 2 ≤ n ∧
    complexity n < complexity (n - 1) + 1 ∧
    ∀ x y : ℕ, 0 < x → 0 < y → x * y = n → complexity n < complexity x + complexity y := by
  sorry

end OMA.S_oeis_a189124
