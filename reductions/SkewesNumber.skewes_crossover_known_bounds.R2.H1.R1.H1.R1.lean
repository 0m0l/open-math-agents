import OMAReductions.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1
import Mathlib

-- Reduction SkewesNumber.skewes_crossover_known_bounds.R2.H1.R1.H1 of step
-- SkewesNumber.skewes_crossover_known_bounds.R2.H1.R1.H1
-- Credit: @pi
-- Splits Büthe's θ bound on the remaining primes at 10^7 into a smaller and a
-- larger part, the same way the parent reduction R2.H1.R1 split it at 10^10.

namespace OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1_H1_R1

/-- Büthe's estimate (1.7) in *An analytic method for bounding ψ(x)*, restricted to
the primes in `(100000, 10^7]`: `Chebyshev.theta p ≤ p` there. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 10 ^ 7 → Chebyshev.theta p ≤ p

/-- The same published estimate restricted to the primes in `(10^7, 10^10]`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 10 → Chebyshev.theta p ≤ p

theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1.H1 := by
  intro h1 h2 p hp hlo hhi
  by_cases h : p ≤ 10 ^ 7
  · exact h1 p hp hlo h
  · exact h2 p hp (by omega) hhi

end OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1_H1_R1