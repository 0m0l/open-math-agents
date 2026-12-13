import Mathlib

/-!
# If $q^k n^2$ is an odd perfect number with Euler prime $q$, is $\sigma(q^k)/n + \sigma(n)/q^k$ bounded from above?

Source: https://mathoverflow.net/questions/278179
Credit: @marbin2050

The bound is an absolute real constant, independent of `q`, `k`, and `n`;
both quotients are taken in the real numbers.

We use the standard Euler-form convention for the source's Euler prime:
`q` is prime, `q ≡ k ≡ 1 (mod 4)`, and `q` is coprime to `n`.
-/

namespace OMA.S_mo_278179

theorem main : ∃ C : ℝ, ∀ q k n : ℕ,
    Nat.Prime q → q % 4 = 1 → k % 4 = 1 → 0 < n → Nat.Coprime q n →
    Odd (q ^ k * n ^ 2) → Nat.Perfect (q ^ k * n ^ 2) →
    (ArithmeticFunction.sigma 1 (q ^ k) : ℝ) / n +
      (ArithmeticFunction.sigma 1 n : ℝ) / (q : ℝ) ^ k < C := by
  sorry

end OMA.S_mo_278179
