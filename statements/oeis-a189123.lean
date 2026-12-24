import Mathlib.Order.Lattice.Nat

/-! David Wilson's first conjecture on integer complexity, recorded at
https://oeis.org/A189123 and stated in https://oeis.org/A005245/a005245.c.txt. -/

namespace OMA.S_oeis_a189123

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

/-- Among positive additive splits of `n`, the split `1 + (n - 1)` attains the minimum
sum of integer complexities. -/
theorem main : ∀ n i : ℕ, 1 < i → i < n →
    complexity (n - 1) + 1 ≤ complexity (n - i) + complexity i := by sorry

end OMA.S_oeis_a189123
