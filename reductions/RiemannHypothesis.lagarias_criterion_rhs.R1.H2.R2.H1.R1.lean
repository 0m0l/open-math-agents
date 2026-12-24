import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2
import Mathlib

-- Source: adapted from https://github.com/kimihiro64/Robin1984 (Apache-2.0)
-- and PrimeNumberTheoremAnd (Apache-2.0), formalizing Guy Robin (1984),
-- Jean-Louis Nicolas (1983), and Jeffrey Lagarias (2002).

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1

open Real MeasureTheory
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * x / (log x) ^ 2

def H2 : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * x / (log x) ^ 2) →
  ∃ M : ℝ,
    IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + log y) / (y ^ 2 * (log y) ^ 2)) (Set.Ioi 2) ∧
    IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / log y + 1 / (log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
    (∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
        log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
          ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + log y) / (y ^ 2 * (log y) ^ 2)) ∧
    Summable (fun p : ℕ => if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
    (∑' p : ℕ, (if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
      M - eulerMascheroniConstant

def H3 : Prop :=
  (∃ M : ℝ,
    IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + log y) / (y ^ 2 * (log y) ^ 2)) (Set.Ioi 2) ∧
    IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / log y + 1 / (log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
    (∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
        log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
          ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + log y) / (y ^ 2 * (log y) ^ 2)) ∧
    Summable (fun p : ℕ => if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
    (∑' p : ℕ, (if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
      M - eulerMascheroniConstant) →
  RiemannHypothesis → ∀ n : ℕ, 74500 ≤ log (n : ℝ) →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2.H1 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1
