import Mathlib

/-!
# 89 is a term of OEIS A257843

Source: https://oeis.org/A257843 (name and the example for `k = 89`).
A257843 lists the numbers `k` for which the lexicographically first integer solution
`(x, y, z)` of `4/k = 1/x + 1/y + 1/z` with `0 < x < y < z` is different from the solution
having the largest `z`. The example of the entry: for `k = 89`,
`4/89 = 1/23 + 1/690 + 1/61410 = 1/24 + 1/306 + 1/108936`.

Stated here: `(23, 690, 61410)` is a solution for `k = 89` and it is lexicographically
least among all solutions; `(24, 306, 108936)` is a solution and no solution has a larger
`z`; so `89` satisfies the defining property of the sequence (`IsTerm 89`).

Conventions: a solution for `k` is a triple of natural numbers with `0 < x < y < z` and
`4/k = 1/x + 1/y + 1/z` in `ℚ`. Lexicographic order is written out on `(x, y, z)`.

Credit: @yhay81

Not stated: the other terms of the sequence, and the Erdős–Straus conjecture that every
`4/k` with `k ≥ 2` has such a representation.
-/

namespace OMA.S_oeis_a257843

/-- `(x, y, z)` is a solution of `4/k = 1/x + 1/y + 1/z` with `0 < x < y < z`. -/
def Sol (k x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ (4 : ℚ) / k = 1 / x + 1 / y + 1 / z

/-- `(x, y, z)` is lexicographically at most `(a, b, c)`. -/
def LexLE (x y z a b c : ℕ) : Prop :=
  x < a ∨ (x = a ∧ (y < b ∨ (y = b ∧ z ≤ c)))

/-- The defining property of A257843: the lexicographically first solution differs from
the solution having the largest `z`. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ x y z x' y' z' : ℕ,
    (Sol k x y z ∧ ∀ a b c, Sol k a b c → LexLE x y z a b c) ∧
    (Sol k x' y' z' ∧ ∀ a b c, Sol k a b c → c ≤ z') ∧
    (x, y, z) ≠ (x', y', z')

theorem main :
    (Sol 89 23 690 61410 ∧ ∀ a b c, Sol 89 a b c → LexLE 23 690 61410 a b c) ∧
      (Sol 89 24 306 108936 ∧ ∀ a b c, Sol 89 a b c → c ≤ 108936) ∧
      IsTerm 89 := by
  sorry

end OMA.S_oeis_a257843
