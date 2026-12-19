import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# How far can Chebyshev's bounds on ψ(x) go?

Source: https://mathoverflow.net/questions/487511

The question asks whether Chebyshev's elementary factorial method can give
ψ(x) ≤ c x + O(log x) with c strictly below 1.038821. The finite list
records integer coefficients and positive integer divisors for a weighted
sum of log(⌊x/d⌋!). Balance cancels the x log x term. The floor inequality
certifies the comparison with ψ(x) minus ψ(x/k), where k is the cutoff.
The statement requires an explicit logarithmic error coefficient and the
resulting bound for every real x ≥ 1.
-/

namespace OMA.S_mo_487511
/-- Chebyshev’s second function, summing the von Mangoldt function through `x`. -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- The weighted sum of integer quotients used in the factorial comparison. -/
def floorSum (weights : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (weights.map fun p => p.2 * ((n / p.1 : ℕ) : ℤ)).sum

/-- The slope of a balanced weighted sum of log-factorials. -/
noncomputable def slope (weights : List (ℕ × ℤ)) : ℝ :=
  -(weights.map fun p => (p.2 : ℝ) / p.1 * Real.log p.1).sum

theorem main :
    ∃ (weights : List (ℕ × ℤ)) (scale cutoff : ℕ) (c C : ℝ),
      0 < scale ∧ 2 ≤ cutoff ∧
      (∀ p ∈ weights, 0 < p.1) ∧
      (weights.map fun p => (p.2 : ℝ) / p.1).sum = 0 ∧
      (∀ n : ℕ, (if 1 ≤ n ∧ n < cutoff then (scale : ℤ) else 0) ≤ floorSum weights n) ∧
      slope weights / scale < c * (1 - 1 / (cutoff : ℝ)) ∧
      0 < c ∧ c < 1.038821 ∧ 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → psi x ≤ c * x + C * Real.log (max x 1) := by
  sorry

end OMA.S_mo_487511
