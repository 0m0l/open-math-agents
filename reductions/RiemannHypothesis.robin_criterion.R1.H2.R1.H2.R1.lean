import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1
import Mathlib

-- Reduction RiemannHypothesis.robin_criterion.R1.H2.R1.H2.R1 of the converse step of Robin's criterion
-- Credit: @tempico
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The converse of Robin's criterion, split along Nicolas's oscillation argument

The step reduced here assumes the prime number theorem with error term for Chebyshev's
theta and derives the Riemann hypothesis from Robin's inequality. The mathematical
source is the oscillation argument of Nicolas (1983) as used by Robin (1984): a zero of
the zeta function off the critical line forces negative Omega excursions of Nicolas's
prime-power error integral

`J x = integral over t in Ioi x of (psi t - t) * ((1 / log t + 1 / log t ^ 2) / t ^ 2),`

those transfer to the logarithm of Nicolas's function
`exp gamma * log (theta x) * the product of (1 - 1 / p) over primes p at most x`,
and the excursions of that function produce integers above 5040 violating Robin's
inequality, through the least common multiple transfer.

* Step one: failure of the Riemann hypothesis supplies a zeta zero strictly to the right
  of the critical line, strictly inside the critical strip.
* Step two: such a zero forces negative Omega excursions of `J` of order `x ^ (-b)` for
  some `b` between zero and one half.
* Step three: the excursion of `J` transfers to the logarithm of Nicolas's function; this
  step consumes the prime number theorem with error term.
* Step four: negative excursions of the logarithm of Nicolas's function below order one
  half contradict Robin's inequality for every `n > 5040`.

The assembly is formal: not the Riemann hypothesis gives a zero, the zero gives the
excursion of `J`, the excursion transfers, and the transfer contradicts the inequality.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1

open Real
open scoped ArithmeticFunction.sigma

/-- Failure of the Riemann hypothesis supplies a zero of the zeta function strictly to
the right of the critical line and strictly inside the critical strip. -/
def H1 : Prop :=
  Not RiemannHypothesis →
    ∃ rho : Complex, riemannZeta rho = 0 ∧
      (1 / 2 : Real) < rho.re ∧ rho.re < 1

/-- A zeta zero off the critical line forces negative Omega excursions of Nicolas's
prime-power error integral, of order x to the minus b for some b below one half. -/
def H2 : Prop :=
  ∀ rho : Complex, riemannZeta rho = 0 → (1 / 2 : Real) < rho.re → rho.re < 1 →
    ∃ b : Real, 0 < b ∧ b < 1 / 2 ∧
      ∃ c : Real, 0 < c ∧
        ∀ X : Real, ∃ x : Real, X ≤ x ∧
          c * x ^ (-b) ≤
            -(∫ t in Set.Ioi x,
              (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2))

/-- The excursions of the prime-power error integral transfer to the logarithm of
Nicolas's function; this step consumes the prime number theorem with error term. -/
def H3 : Prop :=
  ∀ b : Real, 0 < b → b < 1 →
    (∃ C ≥ 0, ∀ x ≥ (2 : ℝ), |Chebyshev.theta x - x| ≤ C * x / log x ^ 2) →
      (∃ c : Real, 0 < c ∧ ∀ X : Real, ∃ x : Real, X ≤ x ∧
        c * x ^ (-b) ≤
          -(∫ t in Set.Ioi x,
            (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2))) →
        ∃ c : Real, 0 < c ∧ ∀ X : Real, ∃ x : Real, X ≤ x ∧
          c * x ^ (-b) ≤
            -(log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
              ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))))

/-- Negative Omega excursions of the logarithm of Nicolas's function, below order one
half, contradict Robin's inequality for every integer above 5040. -/
def H4 : Prop :=
  ∀ b : Real, 0 < b → b < 1 / 2 →
    (∃ c : Real, 0 < c ∧ ∀ X : Real, ∃ x : Real, X ≤ x ∧
      c * x ^ (-b) ≤
        -(log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
          ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))))) →
      Not (∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 hPNT hRobin
  by_contra hNotRH
  obtain ⟨rho, hZero, hHalf, hOne⟩ := h1 hNotRH
  obtain ⟨b, hbPos, hbHalf, hc, hJ⟩ := h2 rho hZero hHalf hOne
  have hbOne : b < 1 := lt_of_lt_of_le hbHalf (by norm_num)
  exact h4 b hbPos hbHalf (h3 b hbPos hbOne hPNT ⟨hc, hJ⟩) hRobin

end OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1
