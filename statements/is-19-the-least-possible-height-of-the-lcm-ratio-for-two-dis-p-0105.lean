import Mathlib

/-!
# Height of the LCM ratio of two disjoint blocks of five consecutive integers

Source: https://lefttosolve.com/p/is-19-the-least-possible-height-of-the-lcm-ratio-for-two-dis-p-0105 (the community proposal's statement field; a quantitative variant of the length-five case of https://www.erdosproblems.com/677)

For every integer `t ≥ 1`, let `L(t) = lcm(t+1, t+2, t+3, t+4, t+5)`. For integers `n ≥ 1` and
`m ≥ n + 5` (so the blocks `{n+1, …, n+5}` and `{m+1, …, m+5}` are disjoint), write
`L(m)/L(n) = a/b` with `a, b` coprime positive integers, and define the height of this ratio to be
`max(a, b)`. Prove or disprove that `max(a, b) ≥ 19` for every such pair `(n, m)`. Equivalently,
is `19 · gcd(L(n), L(m)) ≤ max{L(n), L(m)}` always true? The source adds that the bound is sharp
if true: at `(n, m) = (6, 17)` the two LCMs are `27720` and `263340`, and `L(17)/L(6) = 19/2`.

Conventions:
- `n` and `m` range over `ℕ` (which contains `0`). The hypotheses `1 ≤ n` and `n + 5 ≤ m` are
  exactly the source's ranges `n ≥ 1` and `m ≥ n + 5` for integers, which force both to be
  positive; no subtraction occurs, so there is no truncation.
- `L t` is `(Finset.Icc (t + 1) (t + 5)).lcm id`, Mathlib's least common multiple of the five
  numbers `t + 1, …, t + 5` (equal to formal-conjectures' `lcmInterval t 5`, which is
  `(Finset.Ioc t (t + 5)).lcm id`, the notion used there for Erdős 677). It is defined for every
  `t : ℕ`, but `main` evaluates it only at `t ≥ 1`, as the source does.
- The ratio `L(m)/L(n)` is taken in `ℚ`; `L n > 0`, so there is no division by zero. Mathlib
  stores a rational `q` in lowest terms, `q = q.num / q.den` with `q.den > 0` and `q.num.natAbs`
  coprime to `q.den` (the field `Rat.reduced`). The ratio is positive, so
  `(a, b) = (q.num.natAbs, q.den)` is exactly the source's coprime positive pair, and
  `height q = max a b`.
- The claim is stated in the source's primary form (the height is at least `19`). The source's
  gcd form is the same claim, since `a = L(m)/g` and `b = L(n)/g` with `g = gcd(L(n), L(m))`.
- `main` is the proposition the source asks to prove or disprove, stated positively: every
  admissible pair has height at least `19`. One admissible pair whose reduced terms are both at
  most `18` refutes it.

Not stated here: the sharpness remark (the pair `(6, 17)` has height exactly `19`, so `19` would
then be the least possible height), a finite computation that the source states as a fact rather
than asks; and the background question of Erdős Problem 677 (equality `L(n) = L(m)`, which is
height `1`).

Credit: @cenyejinxi
-/

namespace OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105

/-- `L t = lcm(t + 1, t + 2, t + 3, t + 4, t + 5)`, the least common multiple of the block of five
consecutive integers `t + 1, …, t + 5`. -/
def L (t : ℕ) : ℕ := (Finset.Icc (t + 1) (t + 5)).lcm id

/-- The height `max(a, b)` of a rational number `q = a / b` written in lowest terms: Mathlib's `ℚ`
stores `q` as `q.num / q.den` with `q.den > 0` and `q.num.natAbs` coprime to `q.den`, so for
`q > 0` the pair `(a, b)` is `(q.num.natAbs, q.den)`. -/
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem main :
    ∀ n m : ℕ, 1 ≤ n → n + 5 ≤ m → 19 ≤ height ((L m : ℚ) / (L n : ℚ)) := by
  sorry

end OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105
