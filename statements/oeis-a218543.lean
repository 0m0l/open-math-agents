import Mathlib

/-!
# A218543: odd numbers met on the beanstalk walk from `2^(n+1) - 1` down to `2^n - 1`

Source: https://oeis.org/A218543
Credit: @yhay81

The walk of A071542 iterates `f(x) = x - A000120(x)`, where `A000120(x)` is the number of
`1`s in the binary expansion of `x` (here the sum of the base-`2` digits, `Nat.digits 2`).
`a(n)` is the number of odd numbers encountered when going from `2^(n+1) - 1` to `2^n - 1` by
this walk; by the entry's examples the start `2^(n+1) - 1` is not counted and the end `2^n - 1`
is (e.g. `a(1) = 1`: `3 → 1`, and `a(0) = 0`: `1 → 0`). The data begin
`0, 1, 1, 2, 3, 6, 9, 18, 31, 54, …`.

Stated here:
* for every `n`, the walk from `2^(n+1) - 1` reaches `2^n - 1` after some `t ≥ 1` steps while
  all earlier values are `≥ 2^n` (so it lands exactly on `2^n - 1` when it first drops below
  `2^n`, and `a(n)` is well defined);
* for `n = 0, …, 9`, with such a `t`, the number of steps `j ∈ [1, t]` at which the walk is at an
  odd number is the listed value `a(n)`.

Not stated here: the later data, and the entry's question (why the ratios with A213709 and
A218542 develop so smoothly).
-/

namespace OMA.S_oeis_a218543

/-- `A000120`: the binary weight of `x`. -/
def popcount (x : ℕ) : ℕ := (Nat.digits 2 x).sum

/-- One step of the beanstalk walk, `x ↦ x - A000120(x)`. -/
def f (x : ℕ) : ℕ := x - popcount x

/-- The first ten terms of A218543. -/
def aData : Fin 10 → ℕ := ![0, 1, 1, 2, 3, 6, 9, 18, 31, 54]

theorem main :
    (∀ n : ℕ, ∃ t, 1 ≤ t ∧ f^[t] (2 ^ (n + 1) - 1) = 2 ^ n - 1 ∧
        ∀ j < t, 2 ^ n ≤ f^[j] (2 ^ (n + 1) - 1)) ∧
      ∀ n : Fin 10, ∃ t, 1 ≤ t ∧ f^[t] (2 ^ (n.val + 1) - 1) = 2 ^ n.val - 1 ∧
        (∀ j < t, 2 ^ n.val ≤ f^[j] (2 ^ (n.val + 1) - 1)) ∧
        ((Finset.Icc 1 t).filter fun j => Odd (f^[j] (2 ^ (n.val + 1) - 1))).card = aData n := by
  sorry

end OMA.S_oeis_a218543
