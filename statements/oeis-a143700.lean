import Mathlib

/-!
# OEIS A143700: the least odd `m` minimizing the radical of `m * (2^n - m)`.

Source: https://oeis.org/A143700
Credit: @sia536918-cell

The entry defines `a(n)` as the least odd number `m` minimizing the radical (the product of
the distinct prime divisors, A007947) of `m * (2 ^ n - m)`; the entry notes the connection
with the abc conjecture. OFFSET 1.

`main` states the first 17 terms. The definition was checked independently: scanning the odd
`m` with `0 < m < 2 ^ n` from small to large and keeping the first one with minimal radical
reproduces the entry's data exactly.
-/

namespace OMA.S_oeis_a143700

/-- The radical of `n`: the product of the distinct primes dividing `n` (A007947). -/
def rad (n : Nat) : Nat := n.factorization.support.prod id

/-- The value whose minimum defines `a n`: the radical of `m * (2 ^ n - m)`. -/
def val (n m : Nat) : Nat := rad (m * (2 ^ n - m))

/-- Walk the admissible `m` from small to large, keeping the pair `(m, val n m)` with the
smallest value seen so far; a tie keeps the smaller `m`. -/
def scan (n : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | m :: t =>
      let r := scan n t
      if r.1 = 0 then (m, val n m)
      else if val n m ≤ r.2 then (m, val n m) else r

/-- The admissible candidates for `a n`: the odd `m` with `0 < m < 2 ^ n`. -/
def cands (n : Nat) : List Nat :=
  (List.range (2 ^ n)).filter fun m => m % 2 = 1 ∧ 0 < m

/-- `a n`: the least odd `m` minimizing the radical of `m * (2 ^ n - m)`. -/
def a (n : Nat) : Nat := (scan n (cands n)).1

theorem main :
    a 1 = 1 ∧
    a 2 = 1 ∧
    a 3 = 1 ∧
    a 4 = 1 ∧
    a 5 = 5 ∧
    a 6 = 1 ∧
    a 7 = 3 ∧
    a 8 = 13 ∧
    a 9 = 169 ∧
    a 10 = 25 ∧
    a 11 = 243 ∧
    a 12 = 375 ∧
    a 13 = 11 ∧
    a 14 = 49 ∧
    a 15 = 7 ∧
    a 16 = 3 ∧
    a 17 = 18225 := by
  sorry

end OMA.S_oeis_a143700
