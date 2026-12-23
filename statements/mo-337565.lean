import Mathlib

/-!
# A weighted sum of Jacobi symbols

Stanley Yao Xiao asks for the asymptotic value as the positive real cutoff tends to infinity.
The ordinary Jacobi symbol has positive odd denominator. Even numerators are included.
The quotient of two real powers represents a possibly negative exponent difference.
The Euler factors come from the contribution of the denominator one.

Source: https://mathoverflow.net/questions/337565
Credit: @romius
-/

namespace OMA.S_mo_337565

/-- Weight of a positive numerator and an odd positive denominator. -/
noncomputable def term (m n : ℕ) : ℝ :=
  if Squarefree (m * n) ∧ Odd n then
    (2 : ℝ) ^ m.primeFactors.card / (2 : ℝ) ^ n.primeFactors.card *
      (jacobiSym (m : ℤ) n : ℝ)
  else 0

/-- Both indices are positive. The inner bound is exactly the hyperbolic cutoff. -/
noncomputable def weightedSum (X : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ n ∈ Finset.Icc 1 (⌊X⌋₊ / m), term m n

noncomputable def eulerFactor (p : Nat.Primes) : ℝ :=
  (1 + 2 / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ 2

noncomputable def leadingConstant : ℝ := ∏' p : Nat.Primes, eulerFactor p

/-- The weighted sum has leading term `leadingConstant * X * log X`. -/
theorem main : 0 < leadingConstant ∧
    Filter.Tendsto (fun X : ℝ => weightedSum X / (X * Real.log X))
      Filter.atTop (nhds leadingConstant) := by
  sorry

end OMA.S_mo_337565

