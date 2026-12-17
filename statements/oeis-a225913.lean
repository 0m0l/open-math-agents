import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Logic.Function.Iterate

/-!
# A225913: composite `n` coprime to 6 with `A179382(n)` equal to the odd part of `n - 1`

Source: https://oeis.org/A225913 (M. F. Hasler): composite numbers coprime to 6 such that
`A179382(n) = A000265(n-1)`, the odd part of `n - 1`; data `517, 1525, 1765, ...`.
Credit: @yhay81

Conventions. `A000265(x)`, the odd part of `x`, is `oddPart x`: `x` divided by 2 as long as it
is even and positive (at most `x` halvings are needed, which is the fuel of `oddPartAux`).
`A179382(n)` (https://oeis.org/A179382) is the smallest period of the pseudo-arithmetic
progression with initial term `1` and difference `d = 2n - 1`, where `x <+> y = A000265(x + y)`:
the least `k ≥ 1` with `(t ↦ oddPart (t + d))^[k] 1 = 1`, written with `IsLeast`.

Stated: the first data term, i.e. `517` is the least composite `n` coprime to `6` with
`A179382(n) = A000265(n - 1)`. Not stated: the later terms and the conjecture of A225759 that
inspired the entry.
-/

namespace OMA.S_oeis_a225913

/-- Halve `x` while it is even and positive, at most `f` times. -/
def oddPartAux : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % 2 = 0 ∧ 0 < x then oddPartAux f (x / 2) else x

/-- The odd part of `x` (OEIS A000265; `oddPart 0 = 0`). -/
def oddPart (x : ℕ) : ℕ := oddPartAux x x

/-- One step of the pseudo-arithmetic progression with difference `d`: `t ↦ t <+> d`. -/
def step (d t : ℕ) : ℕ := oddPart (t + d)

/-- `517` is the least composite number coprime to `6` whose `A179382` value (the period of the
progression with difference `2n - 1`) equals the odd part of `n - 1`. -/
theorem main :
    IsLeast {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n 6 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ (step (2 * n - 1))^[k] 1 = 1} (oddPart (n - 1))} 517 := by
  sorry

end OMA.S_oeis_a225913
