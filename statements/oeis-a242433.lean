import Mathlib

/-!
# A242433: Decimal expansion of one of the Pell-Stevenhagen constants.

Source: https://oeis.org/A242433
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry lists the digits of `0.26973184619696...` with the comment: P. Stevenhagen
conjectured that the asymptotic counting function of the squarefree integers for which the negative
Pell equation x^2 - n*y^2 = -1 has an integer solution, was f(n) ~ (6/Pi^2)*P*K*n/sqrt(log(n)).
The formula line reads: (6/Pi^2)*P*K where P is the Pell constant 0.5805775582... and K the
Landau-Ramanujan constant 0.7642236535...

We state the conjectured asymptotic formula for the counting function.

Conventions.
* `f n` is the number of squarefree integers `d` with `1 ≤ d ≤ n` for which `x ^ 2 - d * y ^ 2 = -1`
  has a solution in integers `x`, `y` (for example `d = 1, 2, 5, 10, 13`).
* The Pell constant is `P = 1 - ∏_{k ≥ 0} (1 - 1 / 2 ^ (2 k + 1))` and the Landau-Ramanujan constant
  is `K = (1 / √2) * ∏_{p ≡ 3 (mod 4)} (1 - 1 / p ^ 2) ^ (-1/2)`, the product over primes (the
  definitions on the two MathWorld pages linked from the entry). Both infinite products are
  expressed as limits of their partial products; limits are unique, so `P` and `K` are determined
  by the first two conjuncts.
* `~` is asymptotic equivalence as `n → ∞`, Mathlib's `Asymptotics.IsEquivalent` along `atTop`.
* `log` is the natural logarithm; for `n ≥ 2` the square root is of a positive number.

With these definitions `(6 / π ^ 2) * P * K = 0.26973184...`, the constant of the entry (checked
numerically). Stevenhagen's conjecture has since been proved (Koymans and Pagano, On Stevenhagen's
conjecture, 2022), so this entry is probably settled in the literature; the entry itself still
describes the formula as conjectured.
-/

namespace OMA.S_oeis_a242433

open Filter Topology

/-- The number of squarefree `d` with `1 ≤ d ≤ n` for which the negative Pell equation
`x ^ 2 - d * y ^ 2 = -1` is solvable in integers. -/
noncomputable def f (n : ℕ) : ℕ :=
  Nat.card {d : ℕ // 1 ≤ d ∧ d ≤ n ∧ Squarefree d ∧ ∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1}

/-- Stevenhagen's asymptotic formula `f(n) ~ (6 / π ^ 2) * P * K * n / √(log n)`. -/
theorem main : ∃ P K : ℝ,
    Tendsto (fun N : ℕ => 1 - ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1))) atTop (𝓝 P) ∧
    Tendsto (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 K) ∧
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
      (fun n : ℕ => 6 / Real.pi ^ 2 * P * K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  sorry

end OMA.S_oeis_a242433
