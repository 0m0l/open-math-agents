import Mathlib

/-! Source: https://mathoverflow.net/questions/254941 -/

namespace OMA.S_mo_254941

open scoped BigOperators

/-- Rodrigues' expression for the generalized Laguerre polynomial at positive x. -/
noncomputable def laguerre (n a : ℕ) (x : ℝ) : ℝ :=
  (Real.exp x * iteratedDeriv n (fun t : ℝ => Real.exp ((-1) * t) * t^(n+a)) x) /
    ((n.factorial : ℝ) * x^a)

/-- The alternating integer sum for n! times the value at one. -/
def laguerreNumerator (n a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℤ) * (-1)^j * ((n + a).descFactorial (n - j) : ℤ)

/-- The ratio of consecutive generalized Laguerre values at one has a finite formula using binomial coefficients and falling factorials. -/
theorem main : ∀ n a : ℕ, 0 < a →
  (laguerre n a 1 = 0 ↔ laguerreNumerator n a = 0) ∧
  (laguerreNumerator n a ≠ 0 →
    laguerre (n + 1) a 1 / laguerre n a 1 =
      (laguerreNumerator (n + 1) a : ℝ) /
        (((n : ℝ) + 1) * (laguerreNumerator n a : ℝ))) := by sorry

end OMA.S_mo_254941
