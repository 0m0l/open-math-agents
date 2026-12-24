import Mathlib

/-!
# Is `ζ(3/2)` irrational?

Source: https://mathoverflow.net/questions/377534
Credit: @ymontenegro

Question (MathOverflow 377534, 2020): "Is anything known about the value of
ζ(3/2) = ∑_{n ≥ 1} 1/n^{3/2}? … Do we even know if ζ(3/2) = ∑_{n ≥ 1} 1/n^{3/2} is an irrational
number or not?" The question has no answers. The comments say that next to nothing is known about
this value.

Formalization notes:
- `main` states the affirmative answer to the central question: `ζ(3/2)` is irrational.
- `ζ(3/2)` is written as the series of the source, with real powers `(n+1)^(3/2)` for `n ≥ 0`. The
  series is summable (a `p`-series with `p = 3/2 > 1`), so `tsum` is its genuine sum. It agrees with
  Mathlib's `riemannZeta (3/2)`.
- The side question, whether `ζ(3/2)` is a rational multiple of `∑ (-1)^{n-1}/(n^{3/2} C(2n,n))`,
  is a separate Apéry-type identity question and is not formalized here. In it, the source's unbound
  `k` is read as the summation index `n`.
-/

namespace OMA.S_mo_377534

theorem main : Irrational (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ ((3 : ℝ) / 2))) := by
  sorry

end OMA.S_mo_377534
