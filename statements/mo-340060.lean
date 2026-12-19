import Mathlib

/-!
# A closed form for Riesz's function in the Riemann hypothesis criterion
Source: https://mathoverflow.net/questions/340060

Marcel Riesz's function is `R(x) = sum_{n >= 1} (-1)^n x^n / (zeta(2n) Gamma(n))`.
The asker's question (3) asks whether `R(x)` has a compact form.  The claim below is that for
every real `x` the series converges (the summand is indexed by `n+1` so that `n : Nat` runs
over `n+1 >= 1`) and its sum is the absolutely convergent Moebius-weighted Gaussian-type sum
`R(x) = - x * sum_{k >= 1} mu(k) / k^2 * exp(-x / k^2)`,
and that this right-hand sum itself converges.  The Moebius function enters through
`1 / zeta(s) = sum mu(k) k^(-s)`.
-/

namespace OMA.S_mo_340060


theorem main : ∀ x : ℝ,
    Summable (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * Real.exp (-x / (k : ℝ) ^ 2)) ∧
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
        ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1)))
      (-x * ∑' k : ℕ, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * Real.exp (-x / (k : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_340060
