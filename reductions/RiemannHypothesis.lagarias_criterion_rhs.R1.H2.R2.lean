import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1
import Mathlib

-- Source: adapted from https://github.com/kimihiro64/Robin1984 (Apache-2.0)
-- and PrimeNumberTheoremAnd (Apache-2.0), formalizing Guy Robin (1984),
-- Jean-Louis Nicolas (1983), and Jeffrey Lagarias (2002).

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2

open Real
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, 74500 ≤ log (n : ℝ) →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

def H2 : Prop :=
  ∀ n : ℕ, 5040 < n → n < 7560 →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

def H3 : Prop :=
  ∀ n : ℕ, 7560 ≤ n → n < 720720 →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

def H4 : Prop :=
  ∀ n : ℕ, 720720 ≤ n → log (n : ℝ) < 74500 →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1.H2 := by
  intro h1 h2 h3 h4 hRH n hn
  by_cases hLarge : 74500 ≤ log (n : ℝ)
  · exact h1 hRH n hLarge
  · by_cases h1b : n < 7560
    · exact h2 n hn h1b
    · by_cases h2b : n < 720720
      · exact h3 n (by omega) h2b
      · exact h4 n (by omega) (lt_of_not_ge hLarge)

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2
