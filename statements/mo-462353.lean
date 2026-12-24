import Mathlib

/-!
# The mirror period of the projective line is GKZ hypergeometric

Source: https://mathoverflow.net/questions/462353
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks whether there are instances where the Landau-Ginzburg mirror of a smooth projective
toric Fano variety is governed by a GKZ hypergeometric system, and whether GKZ refers to the period
integral. Scope: main gives one fully explicit instance, the projective line, and nothing about
Fukaya-Seidel categories or tropical skeleta. The mirror is W = x + q / x. The constant term of
W^(2n) is (2n choose n) q^n, so the regularized period is the series with coefficients
(2n choose n) / (2n)!. main shows these equal 1 / (n!)^2 and that the period satisfies
theta^2 I = q I with theta = q d/dq, which is the GKZ system of the point configuration
A = {1, -1} reduced to the variable q.
-/

namespace OMA.S_mo_462353

/-- Coefficient of q^n in the regularized period of W = x + q / x. -/
noncomputable def periodCoeff (n : ℕ) : ℚ :=
  (Nat.centralBinom n : ℚ) / ((2 * n).factorial : ℚ)

/-- The regularized period as a formal power series in q. -/
noncomputable def period : PowerSeries ℚ := PowerSeries.mk periodCoeff

/-- The Euler operator theta = q d/dq. -/
noncomputable def theta (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * PowerSeries.derivative ℚ f

theorem main :
    (∀ n : ℕ, periodCoeff n = 1 / ((n.factorial : ℚ) ^ 2)) ∧
    theta (theta period) = PowerSeries.X * period := by
  sorry

end OMA.S_mo_462353
