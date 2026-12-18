import Mathlib

/-!
# A046963: Bessel function |Y_0(n)| is a monotonically decreasing positive sequence

Source: https://oeis.org/A046963
Credit: @Andyi955

OEIS A046963 (offset 0) is the greedy sequence of positive integers `a(0) = 1, a(1) = 4,
a(2) = 26, a(3) = 29, a(4) = 51, a(5) = 73, a(6) = 95, a(7) = 117, a(8) = 139, a(9) = 161,
a(10) = 183, a(11) = 538, ...` along which `|Y_0(x)|`, the absolute value of the Bessel function
of the second kind of order zero, forms a strictly decreasing sequence of positive numbers:
`a(0) = 1`, and for each `n`, `a(n + 1)` is the smallest integer `m > a(n)` such that
`0 < |Y_0(m)| < |Y_0(a(n))|`.

Chai Wah Wu (Mar 05 2021) conjectured that `a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 11`
(equivalently, given the initial terms, that the generating function is
`(333*x^11 + 19*x^4 - 19*x^3 + 19*x^2 + 2*x + 1) / (x - 1)^2`).

## Encoding

* `besselJ0 x` is the Bessel function of the first kind of order zero,
  `J_0(x) = ∑' k : ℕ, (-1)^k * (x / 2)^(2 * k) / (k!)^2`.
* `besselY0 x` is the Bessel function of the second kind of order zero (Weber/Neumann function),
  defined for `x > 0` by the standard series representation (DLMF 10.8.2):
  `Y_0(x) = (2 / π) * ((log (x / 2) + γ) * J_0(x) - ∑' k : ℕ, (-1)^k * H_k * (x / 2)^(2 * k) / (k!)^2)`,
  where `γ = Real.eulerMascheroniConstant` and `H_k = harmonic k`.
* `a046963` is defined recursively with `a046963 0 = 1` and `a046963 (n + 1)` as the `sInf` in `ℕ`
  of `{m : ℕ | a046963 n < m ∧ 0 < |besselY0 m| ∧ |besselY0 m| < |besselY0 (a046963 n)|}`.
* The recurrence `a(n) = 2 * a(n - 1) - a(n - 2)` for `n > 11` is written without `ℕ`-subtraction
  truncation as `a046963 n + a046963 (n - 2) = 2 * a046963 (n - 1)`.
-/

namespace OMA.S_oeis_a046963

/-- The Bessel function of the first kind of order zero,
`J_0(x) = ∑_{k=0}^∞ (-1)^k (x / 2)^(2k) / (k!)^2`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

/-- The Bessel function of the second kind of order zero (Weber/Neumann function),
`Y_0(x) = (2 / π) ((log (x / 2) + γ) J_0(x) - ∑_{k=0}^∞ (-1)^k H_k (x / 2)^(2k) / (k!)^2)`. -/
noncomputable def besselY0 (x : ℝ) : ℝ :=
  (2 / Real.pi) *
    ((Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ0 x -
      ∑' k : ℕ, (-1 : ℝ) ^ k * (harmonic k : ℝ) * (x / 2) ^ (2 * k) /
        ((Nat.factorial k : ℝ) ^ 2))

/-- OEIS A046963 (offset 0): `a(0) = 1`, and `a(n + 1)` is the smallest integer `m > a(n)` such
that `0 < |Y_0(m)| < |Y_0(a(n))|`. -/
noncomputable def a046963 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      sInf {m : ℕ | a046963 n < m ∧ 0 < |besselY0 m| ∧ |besselY0 m| < |besselY0 (a046963 n)|}

/-- Conjecture of Chai Wah Wu (Mar 05 2021) for OEIS A046963:
`a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 11`. -/
theorem main : ∀ n > 11, a046963 n + a046963 (n - 2) = 2 * a046963 (n - 1) := by
  sorry

end OMA.S_oeis_a046963
