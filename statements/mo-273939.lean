import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_273939

open ArithmeticFunction

/-- The Dedekind psi function `ψ(n) = ∏_{p ∣ n} p^{v_p(n) - 1} (p + 1)` for `n > 0`
(and `ψ(0) = 0`). -/
def dedekindPsi (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

/--
Comparison of the Dedekind psi function `ψ` and the sum-of-divisors function `σ₁`
(MathOverflow 273939, comment on Dedekind `ψ` vs `σ`):
1. For every `n ≠ 0`, `(ψ(n) : ℚ) = n * ∏_{p ∣ n} (1 + 1 / p)`.
2. For every `n : ℕ`, `ψ(n) ≤ σ₁(n)`.
3. For every `n ≠ 0`, `ψ(n) = σ₁(n)` if and only if `n` is squarefree.
-/
theorem main :
    (∀ n : ℕ, n ≠ 0 →
      (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹)) ∧
    (∀ n : ℕ, dedekindPsi n ≤ sigma 1 n) ∧
    (∀ n : ℕ, n ≠ 0 → (dedekindPsi n = sigma 1 n ↔ Squarefree n)) := by
  sorry

end OMA.S_mo_273939
